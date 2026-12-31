import SourceMoment
import CMBranchGeometry

/-! Compute the source rewards for the mass and the fourth moment. The
terminal mean from source-moment-proof is for arbitrary measurable
nonnegative tests. Its integral has no upper truncation in space. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
open SHEUnified.Group11 SHEUnified.Group11.Source
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {q γ : ℝ} {S : Kernel Ω Z} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}


def sourceBox (z : Z) : Prop :=
  z.1 ∈ Ioc (0:ℝ≥0) 1 ∧ |z.2| ≤ 1

def supportedBox (P : Measure Ω) (S : Kernel Ω Z) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ z ∂S ω, sourceBox z

def fourthTest (x : ℝ) := ‖|x-(0:ℝ)|^4‖ₑ

theorem fourthTest_meas : Measurable fourthTest :=
  ((continuous_abs.measurable.comp (measurable_id.sub_const (0:ℝ))).pow_const (4:ℕ)).eNorm

def heatBudget := ∫⁻ r : ℝ, ‖(|r|+1)^4‖ₑ ∂gaussianReal 0 1

theorem heatBudget_finite : heatBudget ≠ ∞ := by
  have h : MemLp id (↑(4:ℕ)) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  have h' : MemLp (fun r : ℝ => |r|+1) (↑(4:ℕ)) (gaussianReal 0 1) := by
    have h0 : MemLp (fun r : ℝ => |r|) (↑(4:ℕ)) (gaussianReal 0 1) := by
      simpa only [id_eq,Real.norm_eq_abs] using h.norm
    exact h0.add (memLp_const (1:ℝ))
  have hi : Integrable (fun r : ℝ => (|r|+1)^4) (gaussianReal 0 1) := by
    have he (r : ℝ) : ‖|r|+1‖ = |r|+1 := Real.norm_of_nonneg (by positivity)
    simpa only [he] using h'.integrable_norm_pow (by norm_num)
  exact ((hasFiniteIntegral_iff_eNorm.mp hi.2)).ne

theorem box_move {z : Z} (hz : sourceBox z) :
    Pheat (((1:ℝ≥0):ℝ)-z.1) z.2 (fun _ => 1) = 1 ∧
      Pheat (((1:ℝ≥0):ℝ)-z.1) z.2 fourthTest ≤ heatBudget := by
  have hz' : z ∈ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1 := hz.1
  have he {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
      Pheat (((1:ℝ≥0):ℝ)-z.1) z.2 f =
      ∫⁻ r, f (Real.sqrt (((1:ℝ≥0):ℝ)-z.1)*r+z.2) ∂gaussianReal 0 1 := by
    have h := move_test 1 z hf
    rw [move,indicator_of_mem hz',indicator_of_mem hz',lintegral_map hf (by fun_prop)] at h
    exact h.symm
  constructor
  · rw [he measurable_const,lintegral_const,measure_univ,mul_one]
  rw [he fourthTest_meas]
  apply lintegral_mono
  intro r
  have hs : Real.sqrt (((1:ℝ≥0):ℝ)-z.1) ≤ 1 :=
    Real.sqrt_le_one.mpr (by simp)
  have hb : |Real.sqrt (((1:ℝ≥0):ℝ)-z.1)*r+z.2| ≤ |r|+1 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hz.2)
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  simp only [fourthTest,sub_zero,Real.eNorm_eq_ofReal_abs,abs_pow,
    abs_abs,abs_of_nonneg (show 0 ≤ |r|+1 by positivity)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hb 4)

theorem source_rewards (hs : supportedBox P S) :
    (reward S 1 (fun _ => 1) =ᵐ[P] fun ω => S ω univ) ∧
    (reward S 1 fourthTest ≤ᵐ[P] heatBudget • (fun ω => S ω univ)) := by
  have e (ω : Ω) (h : ∀ᵐ z ∂S ω, sourceBox z) :
      (S ω).restrict (Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1) = S ω :=
    Measure.restrict_eq_self_of_ae_mem (h.mono fun _ hz => hz.1)
  constructor
  · filter_upwards [hs] with ω h
    rw [reward,e ω h,lintegral_congr_ae (h.mono fun _ hz => (box_move hz).1),
      lintegral_const,one_mul]
  · filter_upwards [hs] with ω h
    rw [reward,e ω h,Pi.smul_apply,smul_eq_mul,← lintegral_const]
    exact lintegral_mono_ae (h.mono fun _ hz => (box_move hz).2)

end DotCM.Mix
#check @DotCM.Mix.fourthTest_meas
#print axioms DotCM.Mix.fourthTest_meas
#check @DotCM.Mix.heatBudget_finite
#print axioms DotCM.Mix.heatBudget_finite
#check @DotCM.Mix.box_move
#print axioms DotCM.Mix.box_move
#check @DotCM.Mix.source_rewards
#print axioms DotCM.Mix.source_rewards
