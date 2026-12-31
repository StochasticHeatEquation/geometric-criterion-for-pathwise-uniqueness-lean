import L13Slab

/- A common finite-rank Euler step for the specified b and the coordinates
   of the original white noise. A step coefficient is chosen once, including
   on the part of the larger domain outside the smaller domain. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.Grid
open OrderChain.Smooth (Frame)
open OrderChain.Coordinate (beta)
open OrderChain.Rank (H Step Input Preserves)
open Unified Unified.Couple.Lip

variable (R : Frame) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P]
    [F.IsRightContinuous] (W : WhiteNoise P F)
    {T L : ℝ} {t : ℕ → ℕ → ℝ} {mesh : ℕ → ℝ}

abbrev Coefficient (Ω : Type*) := Ω → ℕ → ℕ → ℝ → ℝ

def paths (ω : Ω) (i : Fin R.width) (s : ℝ) := beta R W i s.toNNReal ω

def g (b : Coefficient Ω) (ω : Ω) (n j : ℕ) (i : Fin R.width) (y : ℝ) :=
  Real.sqrt 2 * b ω n j y * R.e i y

lemma path_cont (ω : Ω) (i : Fin R.width) : Continuous (paths R W ω i) :=
  (Coordinate.continuous R W i ω).comp continuous_real_toNNReal

def euler (t : ℕ → ℕ → ℝ) (b : Coefficient Ω)
    (A : Step) (a : Ω → Input) (x : Ω → H) (n j : ℕ) (ω : Ω) : H :=
  Rank.scheme t (paths R W ω) (g R b ω) A (a ω) (x ω) n j

lemma bound {b : Coefficient Ω} (hL : 0 ≤ L) (ω : Ω)
    (hb : ∀ n j y, |b ω n j y| ≤ L) :
    ∃ C, 0 ≤ C ∧ ∀ n j i y, |g R b ω n j i y| ≤ C := by
  obtain ⟨M,hM,hm⟩ := R.uniform
  refine ⟨Real.sqrt 2 * L * M,by positivity,?_⟩
  intro n j i y
  rw [g,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hb n j y) (Real.sqrt_nonneg _))
    (hm i y) (abs_nonneg _) (by positivity)

theorem eventual {b : Coefficient Ω} (ht : Rank.Grid T t mesh)
    (hL : 0 ≤ L) (hb : ∀ᵐ ω ∂P, ∀ n j y, |b ω n j y| ≤ L)
    (hm : ∀ᵐ ω ∂P, ∀ n j, Measurable (b ω n j))
    {A B : Step} (hA : ∀ n j, Preserves (A n j) (B n j))
    {a c : Ω → Input} (ha : ∀ᵐ ω ∂P, ∀ n j, 0 ≤ a ω n j ∧ a ω n j ≤ c ω n j)
    {x z : Ω → H} (hx : ∀ᵐ ω ∂P, 0 ≤ x ω ∧ x ω ≤ z ω) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ j, 0 ≤ euler R W t b A a x n j ω ∧
      euler R W t b A a x n j ω ≤ euler R W t b B c z n j ω := by
  filter_upwards [hb,hm,ha,hx] with ω hb' hm' ha' hx'
  obtain ⟨C,hC,hb''⟩ := bound R hL ω hb'
  have hmeas (n j) (i : Fin R.width) : Measurable (g R b ω n j i) :=
    (measurable_const.mul (hm' n j)).mul (R.meas i)
  exact Rank.eventual_order ht (fun i => (path_cont R W ω i).continuousOn)
    hC hb'' hmeas hA ha' hx'.1 hx'.2

lemma gain_read {b : Coefficient Ω} (hL : 0 ≤ L) (ω : Ω)
    (hb : ∀ n j y, |b ω n j y| ≤ L) (hm : ∀ n j, Measurable (b ω n j))
    (n j : ℕ) (x : H) :
    ⇑(Rank.act (Rank.gain t (paths R W ω) (g R b ω) n j) x) =ᵐ[volume] fun y =>
      (1 + ∑ i, (Real.sqrt 2 * b ω n j y * R.e i y) *
        Coordinate.inc R W i (t n j).toNNReal (t n (j+1)).toNNReal ω) * x y := by
  obtain ⟨C,_,hc⟩ := bound R hL ω hb
  exact Rank.gain_act (t:=t) (β:=paths R W ω) (g:=g R b ω)
    (fun k l i => (measurable_const.mul (hm k l)).mul (R.meas i)) hc n j x

end OrderChain.Grid
#check OrderChain.Grid.eventual
#print axioms OrderChain.Grid.eventual
#print axioms OrderChain.Grid.gain_read
