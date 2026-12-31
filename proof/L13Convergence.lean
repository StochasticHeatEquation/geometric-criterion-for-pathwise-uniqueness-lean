import L13Actual

/- Consistency on the exact field implies convergence of the ordered
   Euler scheme. No convergence of Euler trials appears among the inputs.
   Expectations in this module are used on a fixed localization level. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace OrderChain.Stability
open OrderChain.Smooth (Frame)
open OrderChain.Rank (H)
set_option maxHeartbeats 850000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

def ms (P : Measure Ω) (u : Ω → H) := (eLpNorm u 2 P).toReal ^ 2

lemma ms_nonneg (P : Measure Ω) (u : Ω → H) : 0 ≤ ms P u := sq_nonneg _

lemma from_ms {Y : ℕ → Ω → H} {u : Ω → H}
    (hm : ∀ n, MemLp (Y n-u) 2 P) (he : Tendsto (fun n => ms P (Y n-u)) atTop (𝓝 0)) :
    TendstoInMeasure P Y atTop u := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:=2) two_ne_zero
  have h := (Real.continuous_sqrt.tendsto (0:ℝ)).comp he
  have k := (ENNReal.continuous_ofReal.tendsto (Real.sqrt 0)).comp h
  rw [Real.sqrt_zero,ENNReal.ofReal_zero] at k
  exact k.congr' (Eventually.of_forall fun n => by
    simp only [Function.comp_apply,ms,Real.sqrt_sq ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hm n).eLpNorm_lt_top.ne])

abbrev HeatSteps := ℕ → ℕ → H →L[ℝ] H

variable (R : Frame) {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    (W : SheTheorem.WhiteNoise P F) (t : ℕ → ℕ → ℝ) (b : Grid.Coefficient Ω)
    (S : HeatSteps) (a : Ω → Rank.Input) (x : Ω → H) (V : ℕ → ℕ → Ω → H)

def trial (n j : ℕ) :=
  Grid.euler R W t b (fun k l => ⇑(S k l)) a x n j

def error (n j : ℕ) := trial R W t b S a x n j - V n j

def lag (n j : ℕ) :=
  defect R W (S n j) (fun ω => Grid.g R b ω n j) (t n j).toNNReal
    (t n (j+1)).toNNReal (fun ω => a ω n j) (V n j) (V n (j+1))

/-- Conditions to check on one localization level. In particular, the
    sum in 'consistent' involves only the exact comparison target V,
    the actual steps, and the source, with no Euler approximation. -/
structure Consistency (R : Frame) (W : SheTheorem.WhiteNoise P F) (t : ℕ → ℕ → ℝ)
    (b : Grid.Coefficient Ω) (S : HeatSteps) (a : Ω → Rank.Input) (x : Ω → H)
    (V : ℕ → ℕ → Ω → H) (N : ℕ → ℕ) (u : Ω → H) : Prop where
  initial : ∀ n, V n 0 = x
  terminal : ∀ n, V n (N n) = u
  contract : ∀ n j, j < N n → ∀ y, ‖S n j y‖ ≤ ‖y‖
  pred : ∀ n j, j < N n → Measurable[F (t n j).toNNReal] (error R W t b S a x V n j)
  adapted : ∀ n j, j < N n → ∀ i, Measurable[F (t n j).toNNReal]
    (coef R (S n j) (fun ω => Grid.g R b ω n j) (trial R W t b S a x n j) (V n j) i)
  finite : ∀ n j, j ≤ N n → MemLp (error R W t b S a x V n j) 2 P
  square : ∀ n j, j < N n → MemLp (lag R W t b S a V n j) 2 P
  centered : ∀ n j, j < N n → Centered F (t n j).toNNReal P (lag R W t b S a V n j)
  consistent : Tendsto (fun n => ∑ j ∈ Finset.range (N n),
    2 * ms P (lag R W t b S a V n j)) atTop (𝓝 0)

variable {R W t b S a x V} {N : ℕ → ℕ} {u : Ω → H} {T L : ℝ} {mesh : ℕ → ℝ}

theorem convergence (ht : Rank.Grid T t mesh) (mono : ∀ n j, j < N n → t n j ≤ t n (j+1))
    (hL : 0 ≤ L) (hb : ∀ᵐ ω ∂P, ∀ n j y, |b ω n j y| ≤ L)
    (hm : ∀ᵐ ω ∂P, ∀ n j, Measurable (b ω n j))
    (h : Consistency R W t b S a x V N u) :
    TendstoInMeasure P (fun n => trial R W t b S a x n (N n)) atTop u := by
  obtain ⟨M,hM,hb'⟩ := R.uniform
  let C := Real.sqrt 2 * L * M
  have hC : 0 ≤ C := by unfold C; positivity
  let D := fun n j => error R W t b S a x V n j
  let Z := fun n j => lag R W t b S a V n j
  have cell (n j : ℕ) (hj : j < N n) :
      Data R W (t n j).toNNReal (t n (j+1)).toNNReal (S n j)
        (fun ω => Grid.g R b ω n j) C (trial R W t b S a x n j)
        (trial R W t b S a x n (j+1)) (fun ω => a ω n j) (V n j) (V n (j+1)) := by
    refine ⟨Real.toNNReal_mono (mono n j hj),h.contract n j hj,hC,?_,?_,
      h.pred n j hj,h.adapted n j hj,?_,h.centered n j hj⟩
    · filter_upwards [hm] with ω hw i
      exact (measurable_const.mul (hw n j)).mul (R.meas i)
    · filter_upwards [hb] with ω hw i y
      rw [Grid.g,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hw n j y) (Real.sqrt_nonneg _))
        (hb' i y) (abs_nonneg _) (by positivity)
    exact ae_of_all _ fun _ => rfl
  have one (n j : ℕ) (hj : j < N n) : ms P (D n (j+1)) ≤
      (1 + rate R C * (t n (j+1) - t n j)) * ms P (D n j) + 2 * ms P (Z n j) := by
    have k := actual_bound (cell n j hj) (h.finite n j hj.le) (h.finite n (j+1) hj)
      (h.square n j hj)
    have idms {y : Ω → H} (hy : MemLp y 2 P) : ‖hy.toLp _‖ ^ 2 = ms P y :=
      congrArg (fun z : ℝ => z^2) (Lp.norm_toLp _ hy)
    erw [idms (h.finite n (j+1) hj),idms (h.finite n j hj.le),idms (h.square n j hj)] at k
    simp only [Real.coe_toNNReal _ (ht.mem n (j+1)).1,
      Real.coe_toNNReal _ (ht.mem n j).1] at k
    exact k
  have fine (n : ℕ) : MemLp (trial R W t b S a x n (N n)-u) 2 P := by
    rw [← h.terminal n]
    exact h.finite n _ le_rfl
  apply from_ms fine
  have hlim := h.consistent.const_mul (Real.exp (rate R C*T))
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => ms_nonneg _ _) ?_
  intro n
  have e := iterate (u:=fun j => ms P (D n j)) (r:=fun j => 2 * ms P (Z n j))
    (t:=t n) (N:=N n) (rate_nonneg R (L:=C)) (fun j => ms_nonneg _ _)
    (fun j => (ht.mem n j).1) (mono n) (one n)
    (fun j => mul_nonneg (by norm_num) (ms_nonneg _ _))
  have hz : D n 0 = 0 := by
    change x - V n 0 = 0
    rw [h.initial,sub_self]
  have hz' : ms P (D n 0) = 0 := by rw [hz]; simp [ms]
  rw [hz',zero_add] at e
  rw [← h.terminal n]
  refine e.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.mem n (N n)).2 (rate_nonneg _))
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (ms_nonneg _ _)

end OrderChain.Stability
#check OrderChain.Stability.convergence
#print axioms OrderChain.Stability.convergence
