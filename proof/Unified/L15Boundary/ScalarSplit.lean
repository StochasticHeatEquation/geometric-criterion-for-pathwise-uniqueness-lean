import Unified.L15Boundary.KernelReadings

/-! At the branching endpoint it suffices to compute scalar observations
at t = 1 - 1/1024 under the original power transition. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ

variable {i : Option Stable.Index} {α γ b t L : ℝ}
    {K : Unified.Local17.Physical.Law} {ν δ : FM}

variable {u : ℝ≥0}

theorem characteristic_sum (μ π : Measure FM) [IsFiniteMeasure μ] [IsFiniteMeasure π]
    (I : Finset Region) (L : StrongDual ℝ (I → ℝ)) :
    characteristic ((μ.prod π).map sumStates) I L =
      characteristic μ I L * characteristic π I L := by
  have m : Measurable (fun ν => Complex.exp ((L (finiteRead I ν) : ℂ) * Complex.I)) := by
    have h := finiteRead_meas I
    fun_prop
  unfold characteristic
  rw [integral_map sumStates_meas.aemeasurable m.aestronglyMeasurable]
  simp_rw [sumStates,finiteRead_add,map_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  exact integral_prod_mul (fun ν => Complex.exp ((L (finiteRead I ν) : ℂ) * Complex.I))
    (fun ν => Complex.exp ((L (finiteRead I ν) : ℂ) * Complex.I))

def ScalarSplit (K : Unified.Local17.Physical.Law) (u : ℝ≥0) : Prop :=
  ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 → ∀ (I : Finset Region) (L : StrongDual ℝ (I → ℝ)),
    characteristic (K u (ν+δ)) I L =
      characteristic (K u ν) I L * characteristic (K u δ) I L

def ExponentialRead (K : Unified.Local17.Physical.Law) (u : ℝ≥0) : Prop :=
  ∀ (I : Finset Region) (L : StrongDual ℝ (I → ℝ)), ∃ g : ℝ → ℂ,
    ∀ ν : FM, ν ≠ 0 → Integrable g ν.toMeasure ∧
      characteristic (K u ν) I L = Complex.exp (∫ x, g x ∂ν.toMeasure)

theorem ExponentialRead.split (h : ExponentialRead K u) : ScalarSplit K u := by
  intro ν δ nv nd I L
  have nz : ν + δ ≠ 0 := by
    intro e
    apply nv
    apply Subtype.ext
    have le : ν.toMeasure ≤ (ν+δ).toMeasure := fun _ => le_self_add
    rw [e] at le
    exact le_antisymm le (fun _ => bot_le)
  obtain ⟨g,form⟩ := h I L
  obtain ⟨iv,cv⟩ := form ν nv
  obtain ⟨id',cd⟩ := form δ nd
  rw [(form (ν+δ) nz).2,cv,cd,← Complex.exp_add]
  exact congrArg Complex.exp (integral_add_measure iv id')

theorem ScalarSplit.convolution [∀ t, IsMarkovKernel (K t)]
    (h : ScalarSplit K u) : ConvolutionAt K u := by
  intro ν δ nv nd
  apply characteristic_determine
  intro I L
  rw [characteristic_sum,h ν δ nv nd I L]

theorem local_of_scalar (ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (h : ScalarSplit (orderedKernel.{0} i hg) (1-b).toNNReal) :
    localSurvival (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) b := by
  letI : ∀ t, IsMarkovKernel (orderedKernel.{0} i hg t) :=
    atStart.markov (actual_states (ordered_actual.{0} hg)).1
  exact local_of_convolution ha hg hb h.convolution

end SHEUnified.BoundaryFive
