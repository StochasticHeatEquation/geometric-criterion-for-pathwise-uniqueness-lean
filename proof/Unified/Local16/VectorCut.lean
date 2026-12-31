import Unified.Local16.VectorLarge

/-! Removing the first-moment assumption by truncating at positive
amplitude. Each truncation belongs to L¹ and L². -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Vector

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E}

def cut (H : Ω × Point → E) (n : ℕ) :=
  {z | (1:ℝ) ≤ (n:ℝ)*‖H z‖}.indicator H

omit [SecondCountableTopology E] in
theorem cut_pred (h : Pred F H) (n : ℕ) : Pred F (cut H n) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold Pred at h ⊢
  exact h.indicator (measurableSet_le measurable_const (measurable_const.mul h.norm))

theorem pred_sub {K : Ω × Point → E} (h : Pred F H) (k : Pred F K) : Pred F (H - K) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.sub h k

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cut_cases (H : Ω × Point → E) (n : ℕ) (z) : cut H n z = H z ∨ cut H n z = 0 := by
  by_cases hz : (1:ℝ) ≤ (n:ℝ)*‖H z‖ <;> simp [cut,hz]

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cut_limit (H : Ω × Point → E) (z) :
    Tendsto (fun n => cut H n z) atTop (𝓝 (H z)) := by
  by_cases hz : H z = 0
  · simp [cut,hz]
  have hp : 0 < ‖H z‖ := norm_pos_iff.mpr hz
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/‖H z‖))]
    with n hn
  exact (indicator_of_mem (show z ∈ {x | 1 ≤ (n:ℝ)*‖H x‖} from (div_le_iff₀ hp).mp hn) H).symm

variable {M : Measure (Ω × Point)}

theorem cut_one (h : Pred F H) (hi : Integrable (fun z => ‖H z‖^2) M) (n : ℕ) :
    Integrable (cut H n) M := by
  refine (hi.const_mul (n:ℝ)).mono' (cut_pred h n).measurable.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  by_cases hz : 1 ≤ (n:ℝ)*‖H z‖
  · simp only [cut,indicator_of_mem (show z ∈ {x | 1 ≤ (n:ℝ)*‖H x‖} from hz)]
    nlinarith [mul_le_mul_of_nonneg_right hz (norm_nonneg (H z))]
  · simp [cut,hz]
    positivity

omit [SecondCountableTopology E] in
theorem cut_energy (h : Pred F H) (hi : Integrable (fun z => ‖H z‖^2) M) :
    (∀ n, Integrable (fun z => ‖cut H n z‖^2) M) ∧
      Tendsto (fun n => ∫ z, ‖cut H n z‖^2 ∂M) atTop (𝓝 (∫ z, ‖H z‖^2 ∂M)) := by
  have hb (n) : ∀ᵐ z ∂M, ‖‖cut H n z‖^2‖ ≤ ‖H z‖^2 := by
    refine ae_of_all _ fun z => ?_
    rcases cut_cases H n z with e|e <;> simp [e]
  have hm (n) := ((cut_pred h n).measurable.norm.pow_const (2:ℕ)).aestronglyMeasurable (μ := M)
  exact ⟨fun n => hi.mono' (hm n) (hb n),tendsto_integral_of_dominated_convergence _
    hm hi hb (ae_of_all _ fun z => (cut_limit H z).norm.pow 2)⟩

def diff (H : Ω × Point → E) (p : ℕ × ℕ) := cut H p.1 - cut H p.2

theorem diff_energy (h : Pred F H) (hi : Integrable (fun z => ‖H z‖^2) M) :
    (∀ n, Integrable (fun z => ‖diff H n z‖^2) M) ∧
      Tendsto (fun n => ∫ z, ‖diff H n z‖^2 ∂M) atTop (𝓝 0) := by
  have hb (n : ℕ × ℕ) : ∀ᵐ z ∂M, ‖‖diff H n z‖^2‖ ≤ ‖H z‖^2 := by
    refine ae_of_all _ fun z => ?_
    rcases cut_cases H n.1 z with e|e <;> rcases cut_cases H n.2 z with f|f <;>
      simp [diff,e,f]
  have hm (n : ℕ × ℕ) := ((pred_sub (cut_pred h n.1) (cut_pred h n.2)).measurable.norm.pow_const
    (2:ℕ)).aestronglyMeasurable (μ := M)
  refine ⟨fun n => hi.mono' (hm n) (hb n),?_⟩
  rw [← integral_zero (μ := M) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm) (.of_forall hb) hi
    (ae_of_all _ fun z => ?_)
  have ht := cut_limit H z
  simpa only [prod_atTop_atTop_eq,diff,Pi.sub_apply,Function.comp_apply,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
    (((ht.comp tendsto_fst).sub (ht.comp tendsto_snd)).norm.pow 2)

end Unified.Local16.Vector
