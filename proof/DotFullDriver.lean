import DotRecordedActual

/-! One original driver for all components. Equality of the full packed
array is required only almost surely. The observation E retains every
coordinate, including counts in the marked case. -/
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
    {N : ℕ} {D : E → ArrayR}
    {g : ι → QT N → ℝ}

local instance fullPTwo : Fact (1 ≤ ENNReal.ofReal 2) :=
  ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

local instance fullPAlpha (α : Stable.Index) : Fact (1 ≤ ENNReal.ofReal α.val) :=
  ⟨ENNReal.one_le_ofReal.mpr α.property.1.le⟩


open SHEClosed.Actual.PathSpace.Group08 Group17.StableArray
theorem white_record_of_ae {A : Ω → ArrayR} (W : WhiteNoise P F)
    (ha : A =ᵐ[P] packWhite ∘ whiteSheet W) : WhiteRecord W gridIndex A := by
  intro j c hc
  filter_upwards [white_record_full W j c hc,ha] with ω hw he
  rw [he]
  exact hw

theorem jump_record_of_ae {α : Stable.Index} {A : Ω → ArrayR} (J : MarkedPRM α P F)
    (ha : A =ᵐ[P] pack ∘ fullArray J .all) : StableRecord J gridIndex A := by
  intro j c hc
  obtain ⟨I,hi,hw⟩ := stable_record_full J j c hc
  refine ⟨I,hi,?_⟩
  filter_upwards [hw,ha] with ω h he
  rw [he]
  exact h

theorem common_white (Bn : ∀ n, WhiteNoise (Pn n) (Fn n))
    (B : WhiteNoise P F)
    (law : TendstoInDistribution X atTop L Pn P)
    (hD : Continuous D)
    (rn : ∀ n, D ∘ X n =ᵐ[Pn n] packWhite ∘ whiteSheet (Bn n))
    (rl : D ∘ L =ᵐ[P] packWhite ∘ whiteSheet B)
    {f : ι → E → Lp ℝ (ENNReal.ofReal 2) (Clock.spaceTime N)}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Measurable (g i))
    (hb : ∀ i, Bornology.IsBounded (range (g i)))
    (hn : ∀ n i, Source (Pn n) (Fn n) N (X n) (fun x => ⇑(f i x)) (U n i))
    (hl : ∀ i, Source P F N L (fun x => ⇑(f i x)) (V i)) :
    TendstoInDistribution (fun n ω => (X n ω,fun i =>
      white (Bn n) ((hn n i).multiply (hg i) (hb i))
        (read_times (by norm_num : (1:ℝ) ≤ 2) (hf i) (hg i) (hb i))
        (times_supported (g i) (U n i)) ω)) atTop
      (fun ω => (L ω,fun i => white B ((hl i).multiply (hg i) (hb i))
        (read_times (by norm_num : (1:ℝ) ≤ 2) (hf i) (hg i) (hb i))
        (times_supported (g i) (V i)) ω)) Pn P := by
  exact recorded_white (idx:=fun _ => gridIndex) (D:=fun _ => D)
    (fun n _ => Bn n) (fun _ => B) law (fun _ => hD)
    (fun n _ => white_record_of_ae (Bn n) (rn n))
    (fun _ => white_record_of_ae B rl) hf hg hb hn hl

theorem common_jump {α : Stable.Index} (Bn : ∀ n, MarkedPRM α (Pn n) (Fn n))
    (B : MarkedPRM α P F)
    (law : TendstoInDistribution X atTop L Pn P)
    (hD : Continuous D)
    (rn : ∀ n, D ∘ X n =ᵐ[Pn n] pack ∘ fullArray (Bn n) .all)
    (rl : D ∘ L =ᵐ[P] pack ∘ fullArray B .all)
    {f : ι → E → Lp ℝ (ENNReal.ofReal α.val) (Clock.spaceTime N)}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Measurable (g i))
    (hb : ∀ i, Bornology.IsBounded (range (g i)))
    (hn : ∀ n i, Source (Pn n) (Fn n) N (X n) (fun x => ⇑(f i x)) (U n i))
    (hl : ∀ i, Source P F N L (fun x => ⇑(f i x)) (V i)) :
    TendstoInDistribution (fun n ω => (X n ω,fun i =>
      jump (Bn n) ((hn n i).multiply (hg i) (hb i))
        (read_times α.property.1.le (hf i) (hg i) (hb i))
        (times_supported (g i) (U n i)) ω)) atTop
      (fun ω => (L ω,fun i => jump B ((hl i).multiply (hg i) (hb i))
        (read_times α.property.1.le (hf i) (hg i) (hb i))
        (times_supported (g i) (V i)) ω)) Pn P := by
  exact recorded_jump (idx:=fun _ => gridIndex) (D:=fun _ => D)
    (fun n _ => Bn n) (fun _ => B) law (fun _ => hD)
    (fun n _ => jump_record_of_ae (Bn n) (rn n))
    (fun _ => jump_record_of_ae B rl) hf hg hb hn hl

end DotIntegrals.Recorded
end
