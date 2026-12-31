import MeshPenalty
import Unified.Local16.Normalized

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Finset SHEUnified.Group09
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d K : ℝ} {J : ℕ}


def price (V L : ℕ → Ω → ℝ) (w : Ω) (i : ℕ) :=
  V i w + Real.log (1 + L i w)

def prefixEvent (X Y : Paths.Process Ω) (V L : ℕ → Ω → ℝ)
    (J : ℕ) (a p R : ℝ) : Set Ω :=
  {w | (¬∃ t ∈ Set.Icc 0 (meshTime J 0), R < Local16.massDifference X Y w t) ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ J →
      (∑ i ∈ Finset.Ioc 0 n, price V L w i) ≤
        R*((n:ℝ) + 1 + (meshPenalty X Y J a p w : ℝ))}

def priceLevel (R δ : ℝ) := (R+1)/δ

def scaleTest (X Y : Paths.Process Ω) (d : ℝ) (V L : ℕ → Ω → ℝ)
    (J : ℕ) (a D B r : ℝ) (w : Ω) (i : ℕ) : Prop :=
  V i w < D ∧ L i w < Real.exp D - 1 ∧
    r * d ≤ Local16.massDifference X Y w (meshTime J i) ∧
    Local16.massDifference X Y w (meshTime J i) < Real.exp B * (meshScale i : ℝ)^a

theorem massLaw_original (P : Measure Ω) (X Y : Paths.Process Ω) (d : ℝ) :
    massLaw P X Y d = Local16.Bias.law P (Local16.ratio X Y d) 2 := rfl

theorem level_pos {R δ : ℝ} (hr : 0 ≤ R) (hd : 0 < δ) : 0 < priceLevel R δ :=
  div_pos (by linarith) hd

theorem budget_control {V L : ℕ → Ω → ℝ} {a p R δ G B r : ℝ}
    (h : Likelihood P F X Y d) (hr : 0 ≤ R) (hδ : 0 < δ)
    (hv : ∀ i, ∀ w, 0 ≤ V i w) (hl : ∀ i, ∀ w, 0 ≤ L i w)
    (hg : ∀ᵐ w ∂massLaw P X Y d, ∀ i : ℕ, 1 ≤ i → i ≤ J →
      scaleTest X Y d V L J a (priceLevel R δ) B r w i → G ≤ expected P F J K X Y d w i) :
    (massLaw P X Y d).real {w | Budget J a p G B (priceLevel R δ) δ r R (size X Y w)
        (price V L w) (expected P F J K X Y d w)}ᶜ ≤
      (massLaw P X Y d).real (prefixEvent X Y V L J a p R)ᶜ := by
  have := h.prob
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h.grid_positive J,hg] with w hp hlog
  intro hbad he
  have hln i : 0 ≤ Real.log (1 + L i w) := Real.log_nonneg (le_add_of_nonneg_right (hl i w))
  apply hbad
  refine ⟨?_,fun i _ _ => add_nonneg (hv i w) (hln i),?_,?_⟩
  · intro u hu
    exact le_of_not_gt fun hu' => he.1
      ⟨u.toNNReal,⟨bot_le,by rw [mesh_time_zero]; exact Real.toNNReal_mono hu.2⟩,hu'⟩
  · intro n hn hnj
    refine (he.2 n hn hnj).trans ?_
    rw [priceLevel,← mul_assoc,div_mul_cancel₀ _ hδ.ne']
    have ht : 0 ≤ (n:ℝ)+1+(meshPenalty X Y J a p w : ℝ) := by positivity
    exact mul_le_mul (by linarith)
      (add_le_add le_rfl (penalty_le_deficit J a p X Y w)) ht (by linarith)
  · intro i hi hij hw he' hm
    apply hlog i hi hij
    unfold price at hw
    refine ⟨by linarith [hln i],?_,?_,?_⟩
    · have hl' : 1 + L i w < Real.exp (priceLevel R δ) :=
        (Real.log_lt_iff_lt_exp (by linarith [hl i w])).mp (by linarith [hv i w])
      linarith
    · rw [mesh_time_node,← hp.1]
      exact hm
    · rw [mesh_time_node,mesh_scale_real]
      have hs : 0 < scale i ^ a := Real.rpow_pos_of_pos (scale_pos i) _
      exact (div_lt_iff₀ hs).mp ((Real.log_lt_iff_lt_exp (div_pos (hp.2 i) hs)).mp he')

end SHEUnified.DC30
end
#check SHEUnified.DC30.massLaw_original
#print axioms SHEUnified.DC30.massLaw_original
#check SHEUnified.DC30.level_pos
#print axioms SHEUnified.DC30.level_pos
#check SHEUnified.DC30.budget_control
#print axioms SHEUnified.DC30.budget_control
