import Unified.MildBasic
import Mathlib.MeasureTheory.Function.SimpleFuncDense

open MeasureTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Unified.Mild
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Paths.Process Ω}
    {T : ℝ≥0} {J : Test → Ω → ℝ}


theorem Good.mul_const {f : Test} (hf : Good f) (c : ℝ) : Good (fun z => f z * c) := by
  obtain ⟨h,B,hB⟩ := hf
  refine ⟨h.mul_const _,B * ‖c‖,fun z => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

theorem Operator.limit_ae (op : Operator P X T J)
    {f : ℕ → Test} {g : Test} {B : ℝ} {Y : Ω → ℝ}
    (hm : ∀ n, Measurable (f n)) (hb : ∀ n z, ‖f n z‖ ≤ B)
    (hg : Good g) (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => J (f n) ω) atTop (𝓝 (Y ω))) :
    J g =ᵐ[P] Y := by
  obtain ⟨u,hu,he⟩ := (op.limit hm hb hg ht).exists_seq_tendsto_ae
  filter_upwards [he,hy] with ω hω hω'
  exact tendsto_nhds_unique hω (hω'.comp hu.tendsto_atTop)

private theorem mul_nat (op : Operator P X T J) (n : ℕ) {f : Test} (hf : Good f) :
    J (fun z => f z * n) =ᵐ[P] fun ω => J f ω * n := by
  induction n with
  | zero => simp; exact op.zero
  | succ n ih =>
    have he : (fun z => f z * (↑(n+1:ℕ) : ℝ)) = (fun z => f z * n) + f := by
      ext; simp [mul_add]
    rw [he]
    filter_upwards [op.add (hf.mul_const n) hf, ih] with ω hω ihω
    simp only [Pi.add_apply] at hω
    rw [hω, ihω, Nat.cast_succ, mul_add, mul_one]

private theorem mul_int (op : Operator P X T J) (i : ℤ) {f : Test} (hf : Good f) :
    J (fun z => f z * i) =ᵐ[P] fun ω => J f ω * i := by
  cases i with
  | ofNat n => simpa using mul_nat op n hf
  | negSucc n =>
    have h := op.add (hf.mul_const (Int.negSucc n)) (hf.mul_const (n+1:ℕ))
    have he : (fun z => f z * (Int.negSucc n:ℝ)) + (fun z => f z * (↑(n+1:ℕ) : ℝ)) = 0 := by
      ext; simp; ring
    rw [he] at h
    filter_upwards [h,op.zero,mul_nat op (n+1) hf] with ω hω hz hn
    simp only [Pi.add_apply,hz,Pi.zero_apply,hn] at hω
    rw [eq_neg_of_add_eq_zero_left hω.symm]
    simp; ring

private theorem mul_rat (op : Operator P X T J) (q : ℚ) {f : Test} (hf : Good f) :
    J (fun z => f z * q) =ᵐ[P] fun ω => J f ω * q := by
  have h := mul_nat op q.den (hf.mul_const q)
  have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : (fun z => f z * (q:ℝ) * q.den) = (fun z => f z * q.num) := by
    ext
    rw [Rat.cast_def,mul_assoc,div_mul_cancel₀ _ hd]
  rw [he] at h
  filter_upwards [h,mul_int op q.num hf] with ω hω hn
  apply mul_right_cancel₀ hd
  rw [← hω,hn,Rat.cast_def,mul_assoc,div_mul_cancel₀ _ hd]

theorem Operator.mul (op : Operator P X T J) (c : ℝ) {f : Test} (hf : Good f) :
    J (fun z => f z * c) =ᵐ[P] fun ω => J f ω * c := by
  obtain ⟨q,_,_,hq⟩ := Real.exists_seq_rat_strictMono_tendsto c
  obtain ⟨A,hA⟩ := hq.norm.bddAbove_range
  obtain ⟨B,hB⟩ := hf.2
  refine op.limit_ae (f := fun n z => f z * q n) (B := B*A)
    (fun n => (hf.mul_const _).1) (fun n z => ?_) (hf.mul_const c)
    (fun z => hq.const_mul _) ?_
  · rw [norm_mul]
    exact mul_le_mul (hB _) (hA ⟨n,rfl⟩) (norm_nonneg _) ((norm_nonneg _).trans (hB z))
  · filter_upwards [ae_all_iff.mpr (fun n => mul_rat op (q n) hf)] with ω hω
    exact (hq.const_mul (J f ω)).congr' (Eventually.of_forall fun n => (hω n).symm)

variable {K : ℝ → Test} {M : ℝ → Ω → ℝ} {C : ℝ}
    {ν : Measure ℝ} {f : ℝ → ℝ}

private theorem sum_mul (op : Operator P X T J) (hk : ∀ y, Good (K y))
    (hm : ∀ y, M y =ᵐ[P] J (K y)) (s : Finset ℝ) (w : ℝ → ℝ) :
    Good (fun z => ∑ y ∈ s, K y z * w y) ∧
    J (fun z => ∑ y ∈ s, K y z * w y) =ᵐ[P] fun ω => ∑ y ∈ s, M y ω * w y := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨measurable_const,0,fun _ => norm_zero.le⟩,op.zero⟩
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hg := (hk x).mul_const (w x)
    refine ⟨hg.add ih.1, ?_⟩
    filter_upwards [op.add hg ih.1,op.mul (w x) (hk x),ih.2,hm x] with ω hω hmω hi he
    simp only [Pi.add_apply] at hω
    exact hω.trans (by rw [hmω,hi,he])

private theorem finite_weight (hf : Integrable f ν) (q : SimpleFunc ℝ ℝ) (g : ℝ → ℝ) :
    (∫ y, g (q y) * f y ∂ν) =
      ∑ x ∈ q.range, g x * ∫ y in q ⁻¹' {x}, f y ∂ν := by
  let v (x : ℝ) (y : ℝ) := (q ⁻¹' {x}).indicator (fun a => g x * f a) y
  have he (y : ℝ) : g (q y) * f y = ∑ x ∈ q.range, v x y := by
    rw [Finset.sum_eq_single_of_mem (q y) (q.mem_range_self _)]
    · simp [v]
    · intro x _ hx
      simp [v,Ne.symm hx]
  simp_rw [he]
  rw [integral_finsetSum q.range (f := v)
    (fun x _ => (hf.const_mul _).indicator (q.measurableSet_fiber _))]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold v
  rw [integral_indicator (q.measurableSet_fiber _),integral_const_mul]

theorem Operator.finite_average (op : Operator P X T J) (hf : Integrable f ν)
    (hk : ∀ y, Good (K y)) (hm : ∀ y, M y =ᵐ[P] J (K y)) (q : SimpleFunc ℝ ℝ) :
    Good (fun z => ∫ y, K (q y) z * f y ∂ν) ∧
    J (fun z => ∫ y, K (q y) z * f y ∂ν) =ᵐ[P] fun ω => ∫ y, M (q y) ω * f y ∂ν := by
  have he (z) := finite_weight hf q (fun y => K y z)
  have he' (ω) := finite_weight hf q (fun y => M y ω)
  simp_rw [he,he']
  exact sum_mul op hk hm q.range _

private def grid (n : ℕ) : SimpleFunc ℝ ℝ :=
  SimpleFunc.approxOn id measurable_id univ 0 (mem_univ _) n

private theorem grid_limit (hf : Integrable f ν) {g : ℝ → ℝ}
    (hc : Continuous g) (hb : ∀ y, ‖g y‖ ≤ C) :
    Tendsto (fun n => ∫ y, g (grid n y) * f y ∂ν) atTop (𝓝 (∫ y, g y * f y ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => C * ‖f y‖)
    (fun n => (hc.measurable.comp (grid n).measurable).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (hf.norm.const_mul C) (fun n => ae_of_all _ fun y => ?_)
    (ae_of_all _ fun y => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  · have ht : Tendsto (fun n => grid n y) atTop (𝓝 y) :=
      SimpleFunc.tendsto_approxOn measurable_id (mem_univ (0:ℝ))
        (subset_closure (mem_univ y))
    exact ((hc.tendsto y).comp ht).mul_const _

theorem Operator.average (op : Operator P X T J) (hf : Integrable f ν)
    (hk : ∀ y, Measurable (K y)) (hb : ∀ y z, ‖K y z‖ ≤ C)
    (hc : ∀ z, Continuous (fun y => K y z))
    (hm : ∀ y, M y =ᵐ[P] J (K y))
    (ha : ∀ᵐ ω ∂P, Continuous (fun y => M y ω) ∧ ∃ B : ℝ, ∀ y, ‖M y ω‖ ≤ B) :
    J (fun z => ∫ y, K y z * f y ∂ν) =ᵐ[P] fun ω => ∫ y, M y ω * f y ∂ν := by
  have hq := fun n => op.finite_average hf (fun y => ⟨hk y,C,hb y⟩) hm (grid n)
  have ht := fun z => grid_limit hf (hc z) (fun y => hb y z)
  have hu (n : ℕ) (z : ℝ≥0 × ℝ) :
      ‖∫ y, K (grid n y) z * f y ∂ν‖ ≤ ∫ y, C * ‖f y‖ ∂ν := by
    refine norm_integral_le_of_norm_le (hf.norm.const_mul C) (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)
  refine op.limit_ae (fun n => (hq n).1.1) hu ⟨?_,_,fun z =>
    le_of_tendsto (ht z).norm (Eventually.of_forall fun n => hu n z)⟩ ht ?_
  · exact measurable_of_tendsto_metrizable (fun n => (hq n).1.1) (tendsto_pi_nhds.mpr ht)
  · filter_upwards [ha,ae_all_iff.mpr (fun n => (hq n).2)] with ω hω he
    obtain ⟨hmc,B,hmb⟩ := hω
    exact (grid_limit hf hmc hmb).congr' (Eventually.of_forall fun n => (he n).symm)

theorem Operator.average_finite (op : Operator P X T J) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hk : ∀ y, Measurable (K y)) (hb : ∀ y z, ‖K y z‖ ≤ C)
    (hc : ∀ z, Continuous (fun y => K y z))
    (hm : ∀ y, M y =ᵐ[P] J (K y))
    (ha : ∀ᵐ ω ∂P, Continuous (fun y => M y ω) ∧ ∃ B : ℝ, ∀ y, ‖M y ω‖ ≤ B) :
    J (fun z => ∫ y, K y z ∂ν) =ᵐ[P] fun ω => ∫ y, M y ω ∂ν := by
  simpa only [mul_one] using op.average (integrable_const (μ := ν) (1:ℝ)) hk hb hc hm ha

end Unified.Mild
