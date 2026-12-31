import DF5R7Critical
import DF5R7Local

/-! Contract at the original scales. The single quantitative width is
needed for the time integration. The local lemma itself has no such input. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5
open SHEClosed.Actual.Regularity
open Unified.Local17 Unified.JointTransport SHEUnified.Group11.Fibre.DF5
set_option maxRecDepth 1600
set_option maxHeartbeats 235000

universe w z r
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}
    {E R : ℕ → ℝ → ℝ → Ω → ℝ}


variable {K : Physical.Law} {b : ℝ}

theorem eigen_width (e : Rigidity.Spectral K k ρ Φ)
    (q : ∃ A : ℝ, unitWeight K k ρ D₀ (1/4) A) :
    OneWidth K k ρ Φ :=
  ⟨e.rho.1,e.rho.2,e.meas,e.weight,fun d hd hu => e.eigen d ⟨hd,hu⟩,q⟩

theorem white_integrated_local (hg : 1/2 ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.whiteKernel.{z} hg) (Physical.powerIndex 2 γ) ρ Φ)
    (q : ∃ A : ℝ, unitWeight (Shift.whiteKernel.{z} hg) (Physical.powerIndex 2 γ) ρ D₀ (1/4) A)
    (loc : UniformLocal.{w} .white γ b ρ Φ) :
    WhiteIntegrated.{w} γ ρ := by
  intro ν hn S mS Q p G rg cg W A B f g hx hy
  have c : Coupled .white Q G γ ν ν A B f g :=
    ⟨W,(gaussian_iff hn).mpr hx,(gaussian_iff hn).mpr hy⟩
  have g₁ := uniform_grid (j := .white) loc c
  simp only [Driver.order] at g₁
  exact white_integrated_sections hn hx hy hg (eigen_width e q) g₁

theorem jump_integrated_local (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.jumpKernel.{z} (b:=a) hg) (Physical.powerIndex a.val γ) ρ Φ)
    (q : ∃ A : ℝ, unitWeight (Shift.jumpKernel.{z} (b:=a) hg)
      (Physical.powerIndex a.val γ) ρ D₀ (1/4) A)
    (loc : UniformLocal.{w} (.jump a) γ b ρ Φ) :
    JumpIntegrated.{w} a γ ρ := by
  intro ν hn S mS Q p G rg cg D A B f g hx hy
  have c : Coupled (.jump a) Q G γ ν ν A B f g :=
    ⟨D,(stable_iff hn).mpr hx,(stable_iff hn).mpr hy⟩
  have g₁ := uniform_grid (j := .jump a) loc c
  simp only [Driver.order] at g₁
  exact jump_integrated_sections hn hx hy hg (eigen_width e q) g₁

theorem white_integrated_chart (hg : 1/2 ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.whiteKernel.{z} hg) (Physical.powerIndex 2 γ) ρ Φ)
    (q : ∃ A : ℝ, unitWeight (Shift.whiteKernel.{z} hg)
      (Physical.powerIndex 2 γ) ρ D₀ (1/4) A)
    (chart : Rigidity.chartData Φ) (abs : AbsorbedAt.{0} .white γ chart)
    (pos : WhitePositiveInput.{w} γ) (low : WindowLow.{w} .white γ Local20.whiteThreshold) :
    WhiteIntegrated.{w} γ ρ :=
  white_integrated_local hg e q (white_local_eigen hg e chart abs pos low)

theorem white_critical_dimension (hg : 1/2 ≤ γ ∧ γ < 1)
    (ret : WhiteReturn.{r} γ σ) (p : Local19.diracRate (Shift.whiteKernel.{z} hg) (Physical.powerIndex 2 γ) ρ)
    (hi : WhiteIntegrated.{w} γ ρ)
    (dim : 1 - 2 * σ ≤ (3 - 2) / (2 * (1 - γ)) - 1) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ :=
  white_critical_return hg ret p hi ((threshold (by norm_num : (1:ℝ) < 2) le_rfl hg.1 hg.2).mp dim)

theorem jump_integrated_chart (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.jumpKernel.{z} (b:=a) hg) (Physical.powerIndex a.val γ) ρ Φ)
    (q : ∃ A : ℝ, unitWeight (Shift.jumpKernel.{z} (b:=a) hg)
      (Physical.powerIndex a.val γ) ρ D₀ (1/4) A)
    (chart : Rigidity.chartData Φ) (abs : AbsorbedAt.{w} (.jump a) γ chart)
    (low : WindowLow.{w} (.jump a) γ (cutoff a)) :
    JumpIntegrated.{w} a γ ρ :=
  jump_integrated_local a hg e q (jump_local_eigen a hg e chart abs low)

theorem jump_critical_dimension (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (ret : JumpReturn.{r} a γ σ) (p : Local19.diracRate (Shift.jumpKernel.{z} (b:=a) hg) (Physical.powerIndex a.val γ) ρ)
    (hi : JumpIntegrated.{w} a γ ρ)
    (dim : 1 - 2 * σ ≤ (3 - a.val) / (a.val * (1 - γ)) - 1) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false :=
  jump_critical_return a hg ret p hi ((threshold a.property.1 a.property.2.le hg.1 hg.2).mp dim)

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.eigen_width
#print axioms CriticalGeometry.DF5.eigen_width
#check @CriticalGeometry.DF5.white_integrated_local
#print axioms CriticalGeometry.DF5.white_integrated_local
#check @CriticalGeometry.DF5.jump_integrated_local
#print axioms CriticalGeometry.DF5.jump_integrated_local
#check @CriticalGeometry.DF5.white_integrated_chart
#print axioms CriticalGeometry.DF5.white_integrated_chart
#check @CriticalGeometry.DF5.white_critical_dimension
#print axioms CriticalGeometry.DF5.white_critical_dimension
#check @CriticalGeometry.DF5.jump_integrated_chart
#print axioms CriticalGeometry.DF5.jump_integrated_chart
#check @CriticalGeometry.DF5.jump_critical_dimension
#print axioms CriticalGeometry.DF5.jump_critical_dimension
