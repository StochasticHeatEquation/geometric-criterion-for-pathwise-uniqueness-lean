import L14Increment.Paper
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

open Local17
open Theory06.Vague (withinY realVague)
universe v

theorem gap_fixed_kernel (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (h : Group12.Increment.GapCoupling (orderedAlpha i) γ) :
    ∃ (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      Group12.PaperWitness.{v} (orderedAlpha i) γ (orderedKernel.{v} i hg) ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1,
        ZoomBridge.Literal.PaperSmoothing (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b := by
  obtain ⟨K,ρ,H,G,w,sm⟩ :=
    Group12.spectral_and_smoothing_from_gap.{v} (alpha_range i) hg h
  have e := w.2.1 _ (ordered_actual.{v} hg)
  rw [e]
  exact ⟨ρ,H,G,w,sm⟩

def rigidData (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ρ : ℝ) (H : FM → ℝ) : Prop :=
  ρ ∈ Ioo (0:ℝ) (1/2) ∧ Measurable H ∧ H 0 = 0 ∧ (∀ μ, 0 ≤ H μ) ∧
  (⨆ μ : Local17.Physical.State, H μ.val / wide μ.val) = 1 ∧
  (∀ y : ℝ, 0 < y → (∃ μ : FM, y⁻¹ ≤ moment μ 1 ∧ moment μ 128 ≤ y) →
    0 < sInf (H '' {μ | y⁻¹ ≤ moment μ 1 ∧ moment μ 128 ≤ y})) ∧
  (∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ (orderedKernel.{v} i hg) focus
    (powerIndex (orderedAlpha i) γ) b H μ = b ^ ρ * H μ) ∧
  ∀ L : ℝ, 0 < L → ∃ g : Measure ℝ → ℝ,
    (∀ μ : FM, moment μ 128 ≤ L → g μ = H μ) ∧
    ∀ (q : ℕ → Measure ℝ) (μ : Measure ℝ),
      (∀ n, IsLocallyFiniteMeasure (q n)) → IsLocallyFiniteMeasure μ →
      (∀ n, withinY (q n) L) → withinY μ L → realVague q μ →
      Tendsto (fun n => g (q n)) atTop (𝓝 (g μ))

theorem rigid_of_witness {ρ : ℝ} {H : FM → ℝ} {G : Measure ℝ → ℝ}
    (w : Group12.PaperWitness.{v} (orderedAlpha i) γ (orderedKernel.{v} i hg) ρ H G) :
    rigidData.{v} i hg ρ H := by
  obtain ⟨_,_,_,common,unit,_,glob,lev,_⟩ := w
  obtain ⟨hr,hm,h0,hn,_,boxes,eig,_⟩ := common
  refine ⟨hr,hm,h0,fun μ => (hn μ).1,unit,?_,eig,?_⟩
  · intro y hy hex
    obtain ⟨μ,hμ⟩ := hex
    obtain ⟨c,hc,lower⟩ := boxes y hy
    exact lt_of_lt_of_le hc (le_csInf ⟨H μ,μ,hμ,rfl⟩ (by
      rintro _ ⟨ν,hν,rfl⟩
      exact lower ν hν))
  · intro L _
    refine ⟨G,fun μ _ => glob μ,?_⟩
    intro q μ hq hμ yq yμ hv
    exact lev L (fun n => ⟨q n,hq n,yq n⟩) ⟨μ,hμ,yμ⟩ hv

theorem rigid_data_of_gap (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (h : Group12.Increment.GapCoupling (orderedAlpha i) γ) :
    ∃ (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      Group12.PaperWitness.{v} (orderedAlpha i) γ (orderedKernel.{v} i hg) ρ H G ∧
      rigidData.{v} i hg ρ H ∧ ∀ b ∈ Ioo (0:ℝ) 1,
        ZoomBridge.Literal.PaperSmoothing (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b := by
  obtain ⟨ρ,H,G,w,sm⟩ := gap_fixed_kernel.{v} i hg h
  exact ⟨ρ,H,G,w,rigid_of_witness w,sm⟩

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.gap_fixed_kernel
#print axioms SHEUnified.L14Increment.rigid_of_witness
#print axioms SHEUnified.L14Increment.rigid_data_of_gap
