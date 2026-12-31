import Actual.SeriesExtract
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (M : I → FiniteMeasure ℝ) {j : ℕ → ℕ}
    (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop) (b : Scheme 2)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
local notation "Vₙ" => (fun n => pack (D n) (atomic δ (hp n)) M b (hp n) (white_range hg hg'))

def scrub (z : Bundle I) : Bundle I := (z.1,canonicalRaw z.2)

omit [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous] [Countable I] in
theorem scrub_stage (n : ℕ) : scrub ∘ Vₙ n = Vₙ n := by
  funext ω
  exact Prod.ext rfl (canonical_fixed (g:=trace (observed (D n) (atomic δ (hp n)))
    (select (atomic δ (hp n)) (intensity δ))) ω)

omit [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous] in
include hj in
theorem white_limit [IsProbabilityMeasure P] {Z : Ω → Bundle I} (hz : Measurable Z)
    (i : I) (h : RawRealization P F (coord i ∘ Z))
    (law : TendstoInDistribution Vₙ atTop Z Pn P) :
    ∃ W : WhiteNoise P F, TendstoInDistribution Vₙ atTop
      (fun ω => ((Z ω).1,white W ω)) Pn P := by
  have hl : GridLaw P (Prod.snd ∘ (coord i ∘ Z)) := grid_law D hp hj (law.continuous_comp continuous_snd)
  have hn : Continuous (scrub (I:=I)) := continuous_fst.prodMk (canonical_cont.comp continuous_snd)
  have hm := (coord_cont i).measurable.comp hz
  refine ⟨realize_white hm hl h,(law.continuous_comp hn).congr ?_ ?_⟩
  · exact fun n => EventuallyEq.of_eq (scrub_stage D M hp b hg hg' n)
  filter_upwards [white_array hm hl h] with ω hw
  exact Prod.ext rfl hw

include hj in
theorem gaussian_series [Nonempty I] :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure (Bundle I)) (W : WhiteNoise (prob ν) (filtration ν)),
      StrictMono φ ∧ (∀ i, RawRealization (prob ν) (filtration ν) (coord i ∘ read ν)) ∧
      TendstoInDistribution (fun n => Vₙ (φ n)) atTop
        (fun z => ((read ν z).1,white W z)) (fun n => Pn (φ n)) (prob ν) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hj.eventually (eventually_ge_atTop 2))
  let u := fun n => N+n
  have hu : StrictMono u := fun _ _ h => Nat.add_lt_add_left h N
  obtain ⟨φ,ν,hφ,law,h⟩ :=
    series_extract (j:=j ∘ u) (fun n => D (u n)) (fun n => atomic δ (hp (u n))) M b
      (fun n => hp (u n)) (γ:=γ) ⟨by norm_num,le_rfl,hg,hg'⟩
      (fun n => hN _ (Nat.le_add_right _ _)) (C:=2) (by norm_num) (fun n => atomic_scale δ (hp (u n)))
  let i := Classical.arbitrary I
  obtain ⟨W,hW⟩ := white_limit (j:=j ∘ (u ∘ φ))
    (fun n => D (u (φ n))) M (fun n => hp (u (φ n))) (hj.comp (hu.comp hφ).tendsto_atTop)
    b hg hg' (measurable_read ν) i (h i) law
  exact ⟨u ∘ φ,ν,W,hu.comp hφ,h,hW⟩

end SHEClosed.Actual.Tight.Series
