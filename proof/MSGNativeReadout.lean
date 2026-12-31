import MSGAncestorInput
import Unified.DotTakeover.JointSamplingAncestorProjectionPoly14

/- Reuse L01's existing physical readout on the actual selected pair.
   L50 uses an indicator integral and a real time parameter. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples.Native
open Local16 Local16.Ancestor14 Exterior
open Local17.Physical (powerIndex)
open ManyLog (Data Pair Sampling)
open DotTakeover.LocalizedAncestor.Many (oldAt OldCenterInput)
open DotTakeover.JointSampling (pair_box_actual selected_cut_original SelectedAncestorRate
  selected_same_pair_ancestors_poly)
universe w
variable {α γ C : ℝ}
set_option maxHeartbeats 2000000

theorem old_at (p : Pair.{w} α γ) (L C₃ : ℝ) (N : ℕ) (t y : ℝ) :
    (∑ i ∈ lateExact N, (h i)^(-(powerIndex α γ+1/2)) *
      (∫ w in {w | ManyLog.heat (p.Y (t-h i).toNNReal w) (h i) y ≤ C₃*(h i)^powerIndex α γ},
        p.piBall (t-h i) y (L*r i) w ∂p.Q)) = oldAt p L C₃ N t y := by
  have step (i : ℕ) : ManyLog.h i = h i := (FixedGrid.step_eq i).symm
  simp only [oldAt,step,ManyLog.band,lateExact,ManyLog.exponentA,ManyLog.Ordinary.lowerAt]
  apply Finset.sum_congr rfl
  intro i _
  have my : Measurable (p.Y (t-h i).toNNReal) :=
    (Laplace30.scheme_data p.lower).adapted.measurable
  have mh : Measurable (fun w => ManyLog.heat (p.Y (t-h i).toNNReal w) (h i) y) :=
    Absorption.joint_heat.comp (my.prodMk (measurable_const.prodMk measurable_const))
  rw [integral_indicator (measurableSet_le mh (measurable_const (a:=C₃*(h i)^powerIndex α γ)))]
  rfl

theorem read_sum (ok : RootAux.Admissible α γ) (p : Pair.{w} α γ)
    (L C₃ : ℝ) (N : ℕ) (t y : ℝ) (ht : 1 ≤ t) :
    (∑ i ∈ lateExact N, (h i)^(-(powerIndex α γ+1/2)) *
      physicalAncestorObs p.P p.X p.Y t.toNNReal p.m y L (powerIndex α γ) C₃ i) =
        oldAt p L C₃ N t y := by
  have lo : 1 ≤ t.toNNReal := by simpa using Real.toNNReal_mono ht
  simp only [selected_cut_original ok p _ lo,Real.coe_toNNReal _ (show 0 ≤ t by linarith)]
  exact old_at p L C₃ N t y

/-- The selected-sequence output has a single error before the time and center. -/
def OldOnSequence (p : ℕ → Pair.{w} α γ) : Prop :=
    ∃ L C₃ c : ℝ, 1 < L ∧ 1 ≤ C₃ ∧ 0 < c ∧
      ∀ᶠ N : ℕ in atTop, ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧ Tendsto E atTop (𝓝 0) ∧
        ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (1:ℝ) 2, ∀ y : ℝ, |y| ≤ 1 →
          c*(N:ℝ)-E n ≤ oldAt (p n) L C₃ N t y

theorem old_on_sequence (d : Data α γ) (p : ℕ → Pair.{w} α γ)
    (sp : Sampling d p ManyLog.cap) (sel : SelectedAncestorRate p) : OldOnSequence p := by
  obtain ⟨L,B,c,hL,hB,hc,go⟩ := selected_same_pair_ancestors_poly d p sp sel
  refine ⟨L,B,c,hL,hB,hc,?_⟩
  filter_upwards [go] with N hN
  obtain ⟨E,nn,lim,low⟩ := hN
  refine ⟨E,nn,lim,?_⟩
  filter_upwards [low] with n hn t ht y hy
  have lo : 1 ≤ t.toNNReal := by simpa using Real.toNNReal_mono ht.1
  have up : t.toNNReal ≤ 2 := by norm_num; exact ht.2
  have out := hn t.toNNReal lo up y hy
  rw [Real.coe_toNNReal _ (zero_le_one.trans ht.1)] at out
  exact out.trans_eq (old_at (p n) L B N t y)

end Unified.ManySamples.Native
