import RigidClosure.Application

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology CompactlySupported
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY transform)
universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s b S θ : ℝ} {Φ : FM → ℝ}
    {G : Measure ℝ → ℝ} {K : Law} {f : ℝ → ℝ}

open Theory06.Vague (Chart code embed code_inj code_vague state_represents)

/-- The spectral proposition supplies an independent vague extension
for each positive heat cap. Neither cross-cap compatibility nor values
on any larger space need be prescribed in this hypothesis. -/
def levelExtensions (Φ : FM → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ g : Measure ℝ → ℝ,
    (∀ μ : FM, moment μ 128 ≤ L → g μ = Φ μ) ∧
    ∀ (q : ℕ → Measure ℝ) (μ : Measure ℝ),
      (∀ n, IsLocallyFiniteMeasure (q n)) → IsLocallyFiniteMeasure μ →
      (∀ n, withinY (q n) L) → withinY μ L → realVague q μ →
      Tendsto (fun n => g (q n)) atTop (𝓝 (g μ))

theorem levelExtensions.charts (h : levelExtensions Φ) : chartData Φ := by
  intro L
  obtain ⟨g,agree,lim⟩ := h (max 1 L) (by positivity)
  choose μ fin within eq using state_represents L
  let _ : ∀ z, IsLocallyFiniteMeasure (μ z) := fin
  have w (z) : withinY (μ z) (max 1 L) := ⟨(within z).1,(within z).2.trans (le_max_right _ _)⟩
  refine ⟨fun z => g (μ z),?_,?_⟩
  · apply SeqContinuous.continuous
    intro a z ha
    refine lim (fun n => μ (a n)) (μ z) (fun n => fin _) (fin _) (fun n => w _) (w z) ?_
    apply (code_vague (fun n => fin (a n))).mp
    simp_rw [eq]
    exact (continuous_subtypeVal.tendsto z).comp ha
  intro a
  have id : μ (embed L a) = (a.val : Measure ℝ) := code_inj (eq (embed L a))
  change g (μ (embed L a)) = Φ a.val
  rw [id]
  exact agree _ ((show moment a.val 128 ≤ L from a.property).trans (le_max_right _ _))

theorem levelExtensions.extend (h : levelExtensions Φ) (e : Spectral K k ρ Φ) :
    Extends Φ (chartValue h.charts) := chartValue_extends e _

theorem Extends.levels (h : Extends Φ G) : levelExtensions Φ := by
  intro L _
  exact ⟨G,fun μ _ => h.agree μ,fun q μ fq fm b c => h.cont fq fm b c⟩

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.levelExtensions
#print axioms Unified.JointTransport.Rigidity.levelExtensions
#check @Unified.JointTransport.Rigidity.levelExtensions.charts
#print axioms Unified.JointTransport.Rigidity.levelExtensions.charts
#check @Unified.JointTransport.Rigidity.levelExtensions.extend
#print axioms Unified.JointTransport.Rigidity.levelExtensions.extend
#check @Unified.JointTransport.Rigidity.Extends.levels
#print axioms Unified.JointTransport.Rigidity.Extends.levels
