import DotHeat

/-! Direct specialization to Z × (the entire packed driver × the finite
strong field vector). Repeated uses of one component are permitted and
unselected coordinates, counts and the auxiliary variable are retained.
Borel sigma-algebras are taken on the product topology. -/
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace DotIntegrals.Recorded
open SHEClosed.Actual.Limit
open TopologicalSpace SheTheorem Stable SHEClosed.Actual.PathSpace.DotFinite
local instance productPTwo : Fact (1 ≤ ENNReal.ofReal 2) :=
  ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

local instance productPAlpha (α : Stable.Index) : Fact (1 ≤ ENNReal.ofReal α.val) :=
  ⟨ENNReal.one_le_ofReal.mpr α.property.1.le⟩


open SHEClosed.Actual.PathSpace.Group08 Group17.StableArray

abbrev Observation (Z : Type*) (d N : ℕ) (a : ℝ) :=
  Z × ArrayR × (Fin d → Lp ℝ (ENNReal.ofReal a) (Clock.spaceTime N))

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] {d l N : ℕ} {a : ℝ}

local instance (priority := high) observationMeas [Fact (1 ≤ ENNReal.ofReal a)] :
    MeasurableSpace (Observation Z d N a) := borel _

local instance (priority := high) observationBorel [Fact (1 ≤ ENNReal.ofReal a)] :
    BorelSpace (Observation Z d N a) := ⟨rfl⟩

def projection (j : Fin d) (x : Observation Z d N a) :=
  x.2.2 j

theorem projection_cont [Fact (1 ≤ ENNReal.ofReal a)] (j : Fin d) :
    Continuous (projection (Z:=Z) (N:=N) (a:=a) j) :=
  (continuous_apply j).comp (continuous_snd.comp continuous_snd)

variable
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {U : ∀ n, Fin d → Ωn n → Plane → ℝ} {V : Fin d → Ω → Plane → ℝ}
    {g : Fin l → QT N → ℝ}

theorem product_white
    {X : ∀ n, Ωn n → Observation Z d N 2} {L : Ω → Observation Z d N 2}
    (Bn : ∀ n, WhiteNoise (Pn n) (Fn n)) (B : WhiteNoise P F)
    (law : TendstoInDistribution X atTop L Pn P)
    (rn : ∀ n, (fun ω => (X n ω).2.1) =ᵐ[Pn n] packWhite ∘ whiteSheet (Bn n))
    (rl : (fun ω => (L ω).2.1) =ᵐ[P] packWhite ∘ whiteSheet B)
    (hn : ∀ n j, Source (Pn n) (Fn n) N (X n) (fun x => ⇑(projection j x)) (U n j))
    (hl : ∀ j, Source P F N L (fun x => ⇑(projection j x)) (V j))
    (k : Fin l → Fin d) (hg : ∀ i, Measurable (g i))
    (hb : ∀ i, Bornology.IsBounded (range (g i))) :
    TendstoInDistribution (fun n ω => (X n ω,fun i =>
      white (Bn n) ((hn n (k i)).multiply (hg i) (hb i))
        (read_times (by norm_num : (1:ℝ) ≤ 2) (projection_cont (Z:=Z) (N:=N) (a:=2) (k i)) (hg i) (hb i))
        (times_supported (g i) (U n (k i))) ω)) atTop
      (fun ω => (L ω,fun i => white B ((hl (k i)).multiply (hg i) (hb i))
        (read_times (by norm_num : (1:ℝ) ≤ 2) (projection_cont (Z:=Z) (N:=N) (a:=2) (k i)) (hg i) (hb i))
        (times_supported (g i) (V (k i))) ω)) Pn P := by
  exact common_white (E:=Observation Z d N 2) (N:=N) (ι:=Fin l) (X:=X) (L:=L) (g:=g)
    (D:=fun x => x.2.1) (f:=fun i => projection (k i))
    (U:=fun n i => U n (k i)) (V:=fun i => V (k i)) Bn B law
    (continuous_fst.comp continuous_snd) rn rl (fun i => projection_cont (Z:=Z) (N:=N) (a:=2) (k i))
    hg hb (fun n i => hn n (k i)) (fun i => hl (k i))

theorem product_jump {α : Stable.Index}
    {X : ∀ n, Ωn n → Observation Z d N α.val} {L : Ω → Observation Z d N α.val}
    (Bn : ∀ n, MarkedPRM α (Pn n) (Fn n)) (B : MarkedPRM α P F)
    (law : TendstoInDistribution X atTop L Pn P)
    (rn : ∀ n, (fun ω => (X n ω).2.1) =ᵐ[Pn n] pack ∘ fullArray (Bn n) .all)
    (rl : (fun ω => (L ω).2.1) =ᵐ[P] pack ∘ fullArray B .all)
    (hn : ∀ n j, Source (Pn n) (Fn n) N (X n) (fun x => ⇑(projection j x)) (U n j))
    (hl : ∀ j, Source P F N L (fun x => ⇑(projection j x)) (V j))
    (k : Fin l → Fin d) (hg : ∀ i, Measurable (g i))
    (hb : ∀ i, Bornology.IsBounded (range (g i))) :
    TendstoInDistribution (fun n ω => (X n ω,fun i =>
      jump (Bn n) ((hn n (k i)).multiply (hg i) (hb i))
        (read_times α.property.1.le (projection_cont (Z:=Z) (N:=N) (a:=α.val) (k i)) (hg i) (hb i))
        (times_supported (g i) (U n (k i))) ω)) atTop
      (fun ω => (L ω,fun i => jump B ((hl (k i)).multiply (hg i) (hb i))
        (read_times α.property.1.le (projection_cont (Z:=Z) (N:=N) (a:=α.val) (k i)) (hg i) (hb i))
        (times_supported (g i) (V (k i))) ω)) Pn P := by
  exact common_jump (E:=Observation Z d N α.val) (N:=N) (ι:=Fin l) (X:=X) (L:=L) (g:=g)
    (D:=fun x => x.2.1) (f:=fun i => projection (k i))
    (U:=fun n i => U n (k i)) (V:=fun i => V (k i)) Bn B law
    (continuous_fst.comp continuous_snd) rn rl (fun i => projection_cont (Z:=Z) (N:=N) (a:=α.val) (k i))
    hg hb (fun n i => hn n (k i)) (fun i => hl (k i))

end DotIntegrals.Recorded
end
