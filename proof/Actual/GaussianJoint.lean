import Actual.WhiteRealization
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (μ : FiniteMeasure ℝ) {j : ℕ → ℕ}
    (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop) (b : Scheme 2)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
local notation "Vₙ" => (fun n => pairAt (D n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg'))

def normalize (z : State) : State := (z.1,canonicalRaw z.2)

omit [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous] in
theorem normalize_stage (n : ℕ) : normalize ∘ Vₙ n = Vₙ n := by
  funext ω
  exact Prod.ext rfl (canonical_fixed (g:=trace (Driven.observed (D n) (atomic δ (hp n)))
    (select (atomic δ (hp n)) (intensity δ))) ω)

omit [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous] in
include hj in
theorem gaussian_identify [IsProbabilityMeasure P] {Z : Ω → State} (hz : Measurable Z)
    (h : RawRealization P F Z)
    (law : TendstoInDistribution Vₙ atTop Z Pn P) :
    ∃ W : WhiteNoise P F, TendstoInDistribution Vₙ atTop
      (fun ω => ((Z ω).1,white W ω)) Pn P := by
  have hl : GridLaw P (Prod.snd ∘ Z) := grid_law D hp hj (law.continuous_comp continuous_snd)
  have hn : Continuous normalize := continuous_fst.prodMk (canonical_cont.comp continuous_snd)
  refine ⟨realize_white hz hl h,(law.continuous_comp hn).congr ?_ ?_⟩
  · exact fun n => EventuallyEq.of_eq (normalize_stage D μ hp b hg hg' n)
  filter_upwards [white_array hz hl h] with ω hw
  exact Prod.ext rfl hw

include hj in
theorem gaussian_joint :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure State)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Samples ν))) (W : WhiteNoise (sampleLaw ν) G),
      StrictMono φ ∧ RawRealization (sampleLaw ν) G (sampleState ν) ∧
      TendstoInDistribution (fun n => Vₙ (φ n)) atTop
        (fun z => ((sampleState ν z).1,white W z)) (fun n => Pn (φ n)) (sampleLaw ν) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hj.eventually (eventually_ge_atTop 2))
  let u := fun n => N+n
  have hu : StrictMono u := fun _ _ h => Nat.add_lt_add_left h N
  obtain ⟨ν,φ,G,hφ,law,h⟩ :=
    gaussian_extract (j:=j ∘ u) (fun n => D (u n)) μ (fun n => hp (u n)) b
      (fun n => hN _ (Nat.le_add_right _ _)) hg hg'
  obtain ⟨W,hW⟩ := gaussian_identify (j:=j ∘ (u ∘ φ))
    (fun n => D (u (φ n))) μ (fun n => hp (u (φ n))) (hj.comp (hu.comp hφ).tendsto_atTop)
    b hg hg' (sample_meas ν) h law
  exact ⟨u ∘ φ,ν,G,W,hu.comp hφ,h,hW⟩

end SHEClosed.Actual.Tight
