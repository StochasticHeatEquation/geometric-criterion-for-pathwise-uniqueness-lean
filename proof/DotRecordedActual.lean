import DotRecordedDriver
import SchemeChannels

/-! The original observation X may include any Polish auxiliary variables,
density vectors, full rectangle arrays and every mark count. Each pair
of recorded coordinates and field indices can refer to the same driver.
Coordinates are never deleted. Choosing the same W or J at all indices
gives precisely the common-driver version. -/
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace DotIntegrals.Recorded
open SHEClosed.Actual.Limit
open TopologicalSpace SheTheorem Stable SHEClosed.Actual.PathSpace.DotFinite
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [MetrizableSpace E]
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : ∀ n, Ωn n → E} {L : Ω → E} {ι : Type} [Fintype ι]
    {U : ∀ n, ι → Ωn n → Plane → ℝ} {V : ι → Ω → Plane → ℝ}
    {N : ℕ} {idx : ι → Record} {D : ι → E → ArrayR}
    {g : ι → QT N → ℝ}

local instance pTwo : Fact (1 ≤ ENNReal.ofReal 2) :=
  ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

local instance pAlpha (α : Stable.Index) : Fact (1 ≤ ENNReal.ofReal α.val) :=
  ⟨ENNReal.one_le_ofReal.mpr α.property.1.le⟩

theorem recorded_white (Bn : ∀ n, ι → WhiteNoise (Pn n) (Fn n))
    (B : ι → WhiteNoise P F)
    (law : TendstoInDistribution X atTop L Pn P)
    (hD : ∀ i, Continuous (D i))
    (rn : ∀ n i, WhiteRecord (Bn n i) (idx i) (D i ∘ X n))
    (rl : ∀ i, WhiteRecord (B i) (idx i) (D i ∘ L))
    {f : ι → E → Lp ℝ (ENNReal.ofReal 2) (Clock.spaceTime N)}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Measurable (g i))
    (hb : ∀ i, Bornology.IsBounded (range (g i)))
    (hn : ∀ n i, Source (Pn n) (Fn n) N (X n) (fun x => ⇑(f i x)) (U n i))
    (hl : ∀ i, Source P F N L (fun x => ⇑(f i x)) (V i)) :
    TendstoInDistribution (fun n ω => (X n ω,fun i =>
      white (Bn n i) ((hn n i).multiply (hg i) (hb i))
        (read_times (by norm_num : (1:ℝ) ≤ 2) (hf i) (hg i) (hb i))
        (times_supported (g i) (U n i)) ω)) atTop
      (fun ω => (L ω,fun i => white (B i) ((hl i).multiply (hg i) (hb i))
        (read_times (by norm_num : (1:ℝ) ≤ 2) (hf i) (hg i) (hb i))
        (times_supported (g i) (V i)) ω)) Pn P := by
  let r := fun i => read_times (by norm_num : (1:ℝ) ≤ 2) (hf i) (hg i) (hb i)
  have sn := fun n i => (hn n i).multiply (hg i) (hb i)
  have sl := fun i => (hl i).multiply (hg i) (hb i)
  refine graph_many law _ _ (fun n i =>
    (white_meas (Bn n i) (sn n i) (r i) (times_supported (g i) (U n i))).aemeasurable)
    (fun i => (white_meas (B i) (sl i) (r i) (times_supported (g i) (V i))).aemeasurable) ?_
  intro i
  apply proxies (idx:=idx i) law (r i) (hD i)
  intro ε he η hη
  obtain ⟨d,hd,h1,hm⟩ := white_small he hη
  refine ⟨d,hd,?_,?_⟩
  · intro n
    exact white_error (rn n i) (sn n i).represents (sn n i).measurable (sn n i).pred
      ((sn n i).square (r i) (times_supported (g i) (U n i)))
      EventuallyEq.rfl he h1 hm
  · exact white_error (rl i) (sl i).represents (sl i).measurable (sl i).pred
      ((sl i).square (r i) (times_supported (g i) (V i)))
      EventuallyEq.rfl he h1 hm

theorem recorded_jump {α : Stable.Index} (Bn : ∀ n, ι → MarkedPRM α (Pn n) (Fn n))
    (B : ι → MarkedPRM α P F)
    (law : TendstoInDistribution X atTop L Pn P)
    (hD : ∀ i, Continuous (D i))
    (rn : ∀ n i, StableRecord (Bn n i) (idx i) (D i ∘ X n))
    (rl : ∀ i, StableRecord (B i) (idx i) (D i ∘ L))
    {f : ι → E → Lp ℝ (ENNReal.ofReal α.val) (Clock.spaceTime N)}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Measurable (g i))
    (hb : ∀ i, Bornology.IsBounded (range (g i)))
    (hn : ∀ n i, Source (Pn n) (Fn n) N (X n) (fun x => ⇑(f i x)) (U n i))
    (hl : ∀ i, Source P F N L (fun x => ⇑(f i x)) (V i)) :
    TendstoInDistribution (fun n ω => (X n ω,fun i =>
      jump (Bn n i) ((hn n i).multiply (hg i) (hb i))
        (read_times α.property.1.le (hf i) (hg i) (hb i))
        (times_supported (g i) (U n i)) ω)) atTop
      (fun ω => (L ω,fun i => jump (B i) ((hl i).multiply (hg i) (hb i))
        (read_times α.property.1.le (hf i) (hg i) (hb i))
        (times_supported (g i) (V i)) ω)) Pn P := by
  let r := fun i => read_times α.property.1.le (hf i) (hg i) (hb i)
  have sn := fun n i => (hn n i).multiply (hg i) (hb i)
  have sl := fun i => (hl i).multiply (hg i) (hb i)
  refine graph_many law _ _ (fun n i =>
    (jump_meas (Bn n i) (sn n i) (r i) (times_supported (g i) (U n i))).aemeasurable)
    (fun i => (jump_meas (B i) (sl i) (r i) (times_supported (g i) (V i))).aemeasurable) ?_
  intro i
  apply proxies (idx:=idx i) law (r i) (hD i)
  intro ε he η hη
  obtain ⟨d,hd,hm⟩ := modulus_small (zero_lt_one.trans α.property.1)
    (BridgeScale.C_lt_top α).ne he hη
  refine ⟨d,hd,?_,?_⟩
  · intro n
    obtain ⟨I,hi,_,_,hI⟩ := jump_compensated (Bn n i) (sn n i) (r i)
      (times_supported (g i) (U n i))
    exact jump_error (rn n i) (sn n i).represents (sn n i).measurable (sn n i).pred
      hi (EventuallyEq.of_eq hI.symm) he hm
  · obtain ⟨I,hi,_,_,hI⟩ := jump_compensated (B i) (sl i) (r i) (times_supported (g i) (V i))
    exact jump_error (rl i) (sl i).represents (sl i).measurable (sl i).pred
      hi (EventuallyEq.of_eq hI.symm) he hm

end DotIntegrals.Recorded
end
