import Unified.Theory09.StoppedPairs

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

variable {K : ℝ → ℝ → ℝ} {B h l c η : ℝ} {φ : ℝ → ℝ} {n : ℕ}

variable {w : ℝ → ℝ} {b : ℝ}

/-- Signed spatial scale b is √(c/h) in the first slot and its negative
in the transposed slot. -/
def gapPair (U : ℝ → ℝ → ℝ) (b : ℝ) (G : ℝ → ℝ) (y z : ℝ) :=
  U y z * G (b*(y-z))

def weights (w : ℝ → ℝ) (y z : ℝ) := w y * w z

def ordinary (w : ℝ → ℝ) (b l : ℝ) (y z : ℝ) :=
  (deriv (deriv w) y + w y * (b^2*l^2)) * w z

def mixed (w : ℝ → ℝ) (b : ℝ) (y z : ℝ) :=
  (2*b * deriv w y) * w z

def cuspValue (l r : ℝ) := Real.exp (-l*|r|)

def cuspSlope (l r : ℝ) := ((-l*|r|)*Real.exp (-l*|r|)) / r

theorem weight_jet (hh : 0 < h) (k x : ℝ) :
    let w := weight h k x
    (∀ y, HasDerivAt w (deriv w y) y) ∧
    (∀ y, HasDerivAt (deriv w) (deriv (deriv w) y) y) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |w y| ≤ B ∧ |deriv w y| ≤ B ∧ |deriv (deriv w) y| ≤ B := by
  have he : weight h k x = fun y => h ^ (-k) * MildKernel.φ h x 0 y := by
    funext y
    simp only [weight,MildKernel.φ,sub_zero]
  have hd := (MildKernel.smooth h x 0)
  have hd' := (contDiff_infty_iff_deriv.mp hd).2
  obtain ⟨C,hC,hb⟩ := MildKernel.bounds hh x
  rw [he]
  simp only [deriv_const_mul_field']
  refine ⟨fun y => ((hd.differentiable (by simp) y).hasDerivAt.const_mul _),
    fun y => ((hd'.differentiable (by simp) y).hasDerivAt.const_mul _),
    |h ^ (-k)| * C,by positivity,fun y => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hb 0 ⟨le_rfl,le_rfl⟩ y
  simp only [abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left h₁ (abs_nonneg _),mul_le_mul_of_nonneg_left h₂ (abs_nonneg _),
    mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)⟩

theorem slot_parts (hh : 0 < h) (k x b l : ℝ) (hc : Continuous φ)
    (hk : HasCompactSupport φ) (y z : ℝ) :
    let w := weight h k x
    slot (gapPair (weights w) b (smoothCusp l φ)) y z =
      gapPair (ordinary w b l) b (smoothCusp l φ) y z +
      gapPair (mixed w b) b (slope l φ) y z +
      (-2*l*b^2) * gapPair (weights w) b φ y z := by
  intro w
  obtain ⟨hw,hd,_⟩ := weight_jet hh k x
  have he := d2_eq hw hd (fun y => hasDerivAt_const y (1:ℝ))
    (fun y => hasDerivAt_const y (0:ℝ)) (cusp_deriv l hc hk) (cusp_second l hc hk) b 1 y z
  simp only [d2,one_mul,div_one] at he
  simp only [slot,gapPair,weights,ordinary,mixed,w]
  rw [he]
  ring

theorem gap_bounded {U : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {C : ℝ}
    (hu : boundedKernel U B) (b : ℝ) (hg : Measurable G) (h : ∀ r, |G r| ≤ C) :
    boundedKernel (gapPair U b G) (B*C) := by
  refine ⟨hu.1.mul (hg.comp (measurable_const.mul (measurable_fst.sub measurable_snd))),?_⟩
  intro y z
  rw [gapPair,abs_mul]
  exact mul_le_mul (hu.2 _ _) (h _) (abs_nonneg _) ((abs_nonneg _).trans (hu.2 0 0))

theorem jet_bounds (hh : 0 < h) (k x b l : ℝ) :
    let w := weight h k x
    ∃ A B C, boundedKernel (weights w) A ∧ boundedKernel (ordinary w b l) B ∧
      boundedKernel (mixed w b) C := by
  intro w
  obtain ⟨hw,hd,D,hD,hb⟩ := weight_jet hh k x
  have hm : Measurable w := weight_measurable hh k x
  have h₁ : Measurable (deriv w) := measurable_deriv _
  have h₂ : Measurable (deriv (deriv w)) := measurable_deriv _
  refine ⟨D*D,(D+D*|b^2*l^2|)*D,(|2*b| * D)*D,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · unfold Function.uncurry weights
    fun_prop
  · intro y z
    rw [weights,abs_mul]
    exact mul_le_mul (hb y).1 (hb z).1 (abs_nonneg _) hD
  · unfold Function.uncurry ordinary
    fun_prop
  · intro y z
    rw [ordinary,abs_mul]
    apply mul_le_mul _ (hb z).1 (abs_nonneg _) (by positivity)
    refine (abs_add_le ..).trans (add_le_add (hb y).2.2 ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb y).1 (abs_nonneg _)
  · unfold Function.uncurry mixed
    fun_prop
  · intro y z
    rw [mixed,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb y).2.1 (abs_nonneg _))
      (hb z).1 (abs_nonneg _) (by positivity)

end Unified.Theory09
