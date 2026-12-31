import Unified.Theory15.Profiles

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Theory15
open Shift Resolve Stable

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {τ : Ω → ℝ≥0}
  {K : ℝ≥0 → Kernel State State} [∀ t, IsMarkovKernel (K t)]
  {n : ℕ} {B : Set Ω}

open Gaussian
variable {γ : ℝ} {b : Index}

omit [IsProbabilityMeasure P] in
theorem null_paths (α : ℝ) :
    RandomPaths P F α (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) := by
  refine ⟨fun _ => measurable_const,ae_of_all _ fun _ => rfl,
    ae_of_all _ fun _ => IsCadlag.const,fun _ => ae_of_all _ fun _ => continuous_const,
    measurable_const,ae_of_all _ fun p => ?_⟩
  have hc : Continuous (fun _ : ℝ≥0 => (0 : State)) := continuous_const
  rw [hc.continuousWithinAt.leftLim_eq]
  simp [Paths.densityMeasure]

omit [IsProbabilityMeasure P] in
theorem null_fixed : Fixed (fun _ _ => 0) P := by
  intro t ht
  exact ⟨fun _ _ => 0,fun _ => measurable_const,ae_of_all _ fun _ =>
    ⟨continuous_const,by simp [Paths.densityMeasure]⟩⟩

omit [IsProbabilityMeasure P] in
theorem null_dynamics (f : ℝ → ℝ) {I : ℝ≥0 → Ω → ℝ}
    (hi : ∀ᵐ w ∂P, ∀ t, I t w = 0) :
    Dynamics P (fun _ => 0) (fun _ _ => 0) f I := by
  filter_upwards [hi] with w hw
  have hd : Gaussian.drift (Ω:=Ω) (fun _ _ => (0:State)) f w = 0 := by
    funext s
    simp [Gaussian.drift,Gaussian.pair]
  simp [hd,Gaussian.pair,hw]
  exact fun _ => integrable_zero _ _ _

variable [F.IsComplete P] [F.IsRightContinuous]

theorem null_white_integral (W : WhiteNoise P F)
    {H : ℝ≥0 → Ω → ℝ → ℝ} (hp : PredictableField F H) (hz : H = 0) :
    ∃ hl : LocallySquareIntegrable P H, ∀ᵐ w ∂P, ∀ t, localIntegral W hp hl t w = 0 := by
  subst H
  have hl : LocallySquareIntegrable P (0 : ℝ≥0 → Ω → ℝ → ℝ) := by
    intro t
    exact ae_of_all _ fun _ => by simp [pathEnergy,spatialEnergy]
  have hf : MemLp (zeroExtendField (0 : ℝ≥0 → Ω → ℝ → ℝ)) 2
      (volume.prod (P.prod volume)) := by
    have he : zeroExtendField (0 : ℝ≥0 → Ω → ℝ → ℝ) = 0 := by
      funext p
      simp [zeroExtendField]
    rw [he]
    exact MemLp.zero
  refine ⟨hl,localIntegral_eq_continuous_version W hp hl hf
    (X:=fun _ _ => 0) (fun _ => continuous_const) ?_⟩
  intro t
  have ez : integralUpTo W hp hf t = 0 := by
    unfold integralUpTo predictableIntegral
    rw [← map_zero (closureIntegral W)]
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    change (timeWindow_memLp hf 0 t).toLp _ = 0
    have he : zeroExtendField (timeWindow 0 t (0 : ℝ≥0 → Ω → ℝ → ℝ)) = 0 := by
      funext p
      simp [zeroExtendField,timeWindow]
    simp [he]
  rw [ez]
  exact (Lp.coeFn_zero ℝ 2 P).symm

theorem null_white (W : WhiteNoise P F) (hg : 1/2 ≤ γ ∧ γ < 1) :
    WhiteStart W γ (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) := by
  refine ⟨⟨hg,null_paths 2,?_⟩,null_fixed⟩
  intro f hf
  have hγ : γ ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hg.1).ne'
  have hp := predictable_integrand (null_paths (P:=P) (F:=F) 2).predictable γ
    (hf.1.continuous.measurable.comp (measurable_snd (α := ℝ≥0)))
  obtain ⟨hl,he⟩ := null_white_integral W hp (by
    funext s w x
    simp [Gaussian.integrand,Real.zero_rpow hγ])
  refine ⟨hl,null_dynamics f ?_⟩
  filter_upwards [he] with w hw
  intro t
  rw [hw t,mul_zero]

theorem null_jump (N : MarkedPRM b P F) (hg : 1/b.val ≤ γ ∧ γ < 1) :
    JumpStart N γ (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) := by
  refine ⟨⟨hg,null_paths b.val,?_⟩,null_fixed⟩
  intro f _
  refine ⟨fun _ _ => 0,?_,null_dynamics f (ae_of_all _ fun _ _ => rfl)⟩
  have hγ : γ ≠ 0 := (lt_of_lt_of_le (one_div_pos.mpr (zero_lt_one.trans b.2.1)) hg.1).ne'
  have he : (fun z : Ω × Point => markField γ (fun _ _ _ => 0) f z.1 z.2) = 0 := by
    funext z
    simp [markField,Real.zero_rpow hγ]
  rw [he]
  apply IsIntegral.compensated
  · intro T ε hε
    have hclip (n : ℕ) : clipMark n 0 = 0 := by
      simp [clipMark]
    simp [primitive,hclip,not_lt.mpr hε.le]
  · exact measurable_const
  · intro T
    exact ae_of_all _ fun _ => by simp [spent]

end Unified.Theory15
