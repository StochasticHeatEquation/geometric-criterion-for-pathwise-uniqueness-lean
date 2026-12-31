import Unified.Laplace30.FirstFloor
import Unified.Laplace30.FullBridge
import Unified.Laplace30.RelativeHeat

/-! Only one chord, between the base and the selected large increment,
is used in the two gap estimates. Monotonicity follows from B106. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 1600000
variable {α γ L b : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}


def Chord (G : State → ℝ) (μ π₀ : State) (M z : ℝ) : Prop :=
  G (μ + z.toNNReal • π₀) ≤ (z/M)*G (μ + M.toNNReal • π₀) + (1-z/M)*G μ

theorem chord_of_convex {G : State → ℝ} (hc : StartConvex G) (μ π₀ : State)
    {M z : ℝ} (hM : 1 ≤ M) (hz : z ∈ Icc (0:ℝ) 1) :
    Chord G μ π₀ M z := by
  have hm : 0 < M := by linarith
  let a := (z/M).toNNReal
  let b := (1-z/M).toNNReal
  have haz : 0 ≤ z/M := div_nonneg hz.1 hm.le
  have ha1 : z/M ≤ 1 := (div_le_one hm).mpr (hz.2.trans hM)
  have ea : (a:ℝ) = z/M := Real.coe_toNNReal _ haz
  have eb : (b:ℝ) = 1-z/M := Real.coe_toNNReal _ (sub_nonneg.mpr ha1)
  have eab : a+b=1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add,ea,eb,NNReal.coe_one]
    ring
  have em : a * M.toNNReal = z.toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul,ea,Real.coe_toNNReal M hm.le,Real.coe_toNNReal z hz.1,
      div_mul_cancel₀ _ hm.ne']
  have h := hc (μ+M.toNNReal • π₀) μ a b eab
  rw [smul_add,smul_smul,em,add_right_comm,← add_smul,eab,one_smul,ea,eb] at h
  exact h

theorem chord_increment {G : State → ℝ} (μ π₀ : State)
    {M z L : ℝ} (hM : 1 ≤ M) (hz : z ∈ Icc (0:ℝ) 1)
    (hl : L ≤ G μ) (hg : G (μ + M.toNNReal • π₀) ≤ L/2)
    (h : Chord G μ π₀ M z) : L/(2*M) * z ≤ G μ - G (μ + z.toNNReal • π₀) := by
  have hm : 0 < M := by linarith
  have haz : 0 ≤ z/M := div_nonneg hz.1 hm.le
  have h' := mul_le_mul_of_nonneg_left (show L/2 ≤ G μ - G (μ + M.toNNReal • π₀)
    by linarith) haz
  rw [show L/(2*M) * z = z/M*(L/2) by ring]
  unfold Chord at h
  linarith

theorem chord_gap (hs : SchemeTerminal.{u} r γ T P) (ht : 0 < T)
    (ok : RootAux.Admissible α γ) (hf : Test f L) (μ π₀ : State)
    {M z D : ℝ} (hM : 1 ≤ M) (hz : z ∈ Icc (0:ℝ) 1)
    (hl : D ≤ value P f μ) (hg : value P f (M.toNNReal • π₀) ≤ D/2)
    (h : Chord (value P f) μ π₀ M z) :
    D/(2*M) * z ≤ delta P f μ (z.toNNReal • π₀) := by
  apply chord_increment μ π₀ hM hz hl _ h
  rw [add_comm]
  exact (sub_nonneg.mp (hs.delta_heat ok ht hf _ μ).1).trans hg

end Unified.Laplace30.Coarse
