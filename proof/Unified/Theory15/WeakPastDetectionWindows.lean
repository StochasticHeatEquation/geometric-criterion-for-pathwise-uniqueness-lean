import Unified.Theory09.OrderedPowerShortOrbit

/-! It suffices to control the added process at a single physical time.
The choice of the ordered weak pair can depend on the window. Its
two drivers need not coincide. No quantitative survival estimate on
a common-driver difference follows from order alone. -/
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory hiding moment moment_zero
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Physical
universe u v
variable {i : Option Stable.Index} {γ b : ℝ}

def boundaryWindowPairs (i : Option Stable.Index) (γ b : ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ C : ℝ, 0 ≤ C ∧
    ∀ ν δ : FM, δ ≠ 0 → ∃ w : OrderedWeakPair.{u} i γ ν δ,
      originalWindow w (1-b).toNNReal L ≤ C * moment δ 4

theorem boundary_window_from_original (hb : b ∈ Ioo (0:ℝ) 1)
    {w : OrderedWeakFamily.{u} i γ} (h : originalSurvival w) :
    boundaryWindowPairs.{u} i γ b := by
  intro L hl
  obtain ⟨C,hc,bd⟩ := h (1-b) ⟨sub_pos.mpr hb.2,sub_le_self _ hb.1.le⟩ L hl
  exact ⟨C,hc,fun ν δ hd => ⟨w ν δ hd,bd ν δ hd⟩⟩

theorem boundary_local_survival (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hb : b ∈ Ioo (0:ℝ) 1) (pair : boundaryWindowPairs.{u} i γ b) :
    localSurvival (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b := by
  have eq : orderedKernel.{v} i hg = orderedKernel.{u} i hg :=
    (Theory09.ordered_kernel_universe.{v} hg).symm.trans
      (Theory09.ordered_kernel_universe.{u} hg)
  rw [eq]
  intro R hr
  obtain ⟨C,hc,small⟩ := pair (Real.sqrt b * R) (mul_pos (Real.sqrt_pos.mpr hb.1) hr)
  choose w bound using small
  refine ⟨C * Real.sqrt 32,mul_nonneg hc (Real.sqrt_nonneg _),?_⟩
  intro μ ν le ne
  obtain ⟨hd,p,⟨pr,fst,snd,ord⟩,bad⟩ := ordered_pair_output hg w le ne hb.1
    (powerIndex (orderedAlpha i) γ)
  refine ⟨p,pr,fst,snd,ord,?_⟩
  rw [bad R,mul_assoc]
  exact (bound ν (variation μ ν) hd).trans
    (mul_le_mul_of_nonneg_left (ordered_four_moment _) hc)

theorem boundary_window_smoothing (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (pair : boundaryWindowPairs.{u} i γ b) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
    localSurvival K k b ∧ survivalGate K k b ∧
      Smoothing (transition K k b) V (modulus Y cost (1/8)) := by
  let K := orderedKernel.{v} i hg
  have actual := ordered_actual.{v} hg
  obtain ⟨starts,unit,_⟩ := actual_states actual
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov starts
  have one : unitMean K := fun μ => (unit μ).2.2
  have ini : ∀ μ, K 0 μ = Measure.dirac μ := fun μ => (unit μ).1
  have scale := actual_scaling actual
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have surv : localSurvival K (powerIndex (orderedAlpha i) γ) b :=
    boundary_local_survival hg bi pair
  have gate := gate_of_local scale one ini hb surv
  have hc : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,bi.2.le⟩
  exact ⟨surv,gate,smoothing_of_gate hc (heat_of_unit scale one ini b hc) gate⟩

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_window_from_original
#print axioms Unified.Local17.Physical.boundary_window_from_original
#check @Unified.Local17.Physical.boundary_local_survival
#print axioms Unified.Local17.Physical.boundary_local_survival
#check @Unified.Local17.Physical.boundary_window_smoothing
#print axioms Unified.Local17.Physical.boundary_window_smoothing
