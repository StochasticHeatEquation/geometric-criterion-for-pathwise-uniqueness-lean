import DotBias6.CutMomentWindow
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Real
open Unified.Local16 Unified.Couple Unified.Stable SHEUnified.Group11
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotBias6
universe v

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} {X Y : Paths.Process Ω} {T r t : ℝ≥0} {d b q w : ℝ}

theorem read_adapted (h : Adapted F X) (T : ℝ≥0) : Adapted F (readPath T X) :=
  fun t => (h (min t T)).mono (F.mono (min_le_left ..)) le_rfl

theorem read_order (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, ∀ t, (readPath T Y t ω : Measure ℝ) ≤ (readPath T X t ω : Measure ℝ) :=
  ho.mono fun ω h t => h _ (min_le_right t T)

theorem read_mass_cadlag (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IsCadlag (massDifference (readPath T X) (readPath T Y) ω) :=
  (massDifference_cadlag hx hy).mono fun _ h => pinAt_cadlag h T

theorem read_mass_eq (ht : t ≤ T) (X Y : Paths.Process Ω) (ω : Ω) :
    massDifference (readPath T X) (readPath T Y) ω t = massDifference X Y ω t := by
  simp only [massDifference,readPath,min_eq_left ht]

theorem read_target (X Y : Paths.Process Ω) (r : ℝ≥0) (q : ℝ) :
    WeakCut.target (readPath 2 X) (readPath 2 Y) r q = WeakCut.target X Y r q := by
  funext ω
  unfold WeakCut.target
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  rw [read_mass_eq ht.2]

theorem read_massExceeds (X Y : Paths.Process Ω) (r T : ℝ≥0) (b : ℝ) :
    massExceeds (readPath T X) (readPath T Y) r T b = massExceeds X Y r T b := by
  ext ω
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,by rwa [read_mass_eq hs.2] at h⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,by rwa [read_mass_eq hs.2]⟩

theorem read_logHit (X Y : Paths.Process Ω) (d : ℝ) (T : ℝ≥0) (b : ℝ) :
    logHit (ratio (readPath T X) (readPath T Y) d) T b = logHit (ratio X Y d) T b := by
  rw [read_ratio]
  ext ω
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,by rwa [pinAt_eq hs] at h⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,by rwa [pinAt_eq hs]⟩

theorem read_firstOvershoot (X Y : Paths.Process Ω) (d : ℝ) (T : ℝ≥0) (b w : ℝ) :
    firstOvershoot (ratio (readPath T X) (readPath T Y) d) T b w =
      firstOvershoot (ratio X Y d) T b w := by
  rw [read_ratio]
  ext ω
  constructor
  · rintro ⟨t,ht,h,k⟩
    refine ⟨t,ht,?_,by rwa [pinAt_eq ht] at k⟩
    intro s hs
    simpa only [pinAt_eq (hs.le.trans ht)] using h s hs
  · rintro ⟨t,ht,h,k⟩
    refine ⟨t,ht,?_,by rwa [pinAt_eq ht]⟩
    intro s hs
    rw [pinAt_eq (hs.le.trans ht)]
    exact h s hs

theorem read_no_down
    (hc : ∀ᵐ ω ∂P, IsCadlag (massDifference X Y ω))
    (hj : ∀ᵐ ω ∂P, ∀ t > 0, t ≤ T →
      Function.leftLim (massDifference X Y ω) t ≤ massDifference X Y ω t) :
    ∀ᵐ ω ∂P, ∀ t > 0, Function.leftLim (massDifference (readPath T X) (readPath T Y) ω) t ≤
      massDifference (readPath T X) (readPath T Y) ω t := by
  let M := fun r w => massDifference X Y w r
  filter_upwards [hc,hj] with ω hk h t ht
  change Function.leftLim (fun r => pinAt M T r ω) t ≤ pinAt M T t ω
  by_cases ht' : t ≤ T
  · rw [pinAt_left M ω ht' ht hk,pinAt_eq ht']
    exact h t ht ht'
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have he : Tendsto (fun r => pinAt M T r ω) (𝓝[<] t) (𝓝 (pinAt M T t ω)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (lt_of_not_ge ht'))] with r hr
    simp only [pinAt,min_eq_right (le_of_lt hr),min_eq_right (le_of_not_ge ht')]
  exact (leftLim_eq_of_tendsto he).le

#print axioms read_target
#print axioms read_massExceeds
#print axioms read_firstOvershoot
#print axioms read_no_down
end DotBias6
