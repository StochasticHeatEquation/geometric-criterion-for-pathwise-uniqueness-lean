import Unified.Local16.WeightedStopRestrictionSolution14
import Unified.Theory11.AtomicHilbertTransfer14

/- Clock of the difference of two stopped heat coefficients on the
   physical slab. Times, exponents, fields, and stopping times may differ
   between experiments. The two noises in each difference are identical. -/
noncomputable section
open MeasureTheory Filter Set Unified SheTheorem
open scoped NNReal ENNReal Unified.Conv Topology
namespace SHEG14.Physical
open Selected

variable {Ω : Type*} {τ σ : Ω → ℝ≥0} {T : ℝ≥0} {γ δ : ℝ}
    {u v : Paths.Field Ω}

def amplitude (τ : Ω → ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) :=
  stopped τ (fun s ω y => (u s ω y : ℝ)^γ)

def input (T : ℝ≥0) (τ : Ω → ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) :=
  stopped τ (Conv.integrand T γ u)

theorem input_value (T : ℝ≥0) (τ : Ω → ℝ≥0) (γ : ℝ) (u : Paths.Field Ω)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    input T τ γ u s ω y = amplitude τ γ u s ω y • Conv.atom T s y := by
  unfold input amplitude stopped SHEClosed.Actual.clip
  split
  · rfl
  · exact (zero_smul ℝ _).symm

theorem difference_energy (T : ℝ≥0) (τ σ : Ω → ℝ≥0) (γ δ : ℝ)
    (u v : Paths.Field Ω) (ω : Ω) (p : ℝ × ℝ) :
    ‖(input T τ γ u - input T σ δ v) p.1.toNNReal ω p.2‖ₑ ^ (2:ℝ) =
    ‖(amplitude τ γ u - amplitude σ δ v) p.1.toNNReal ω p.2‖ₑ ^ (2:ℝ) *
      energy T p.1 ^ (2:ℝ) := by
  simp only [Pi.sub_apply,input_value,← sub_smul,← ofReal_norm]
  rw [norm_smul,atom_factor,ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  rfl

def error (T : ℝ≥0) (τ σ : Ω → ℝ≥0) (γ δ : ℝ)
    (u v : Paths.Field Ω) (ω : Ω) :=
  ∫⁻ p : ℝ × ℝ, ‖(amplitude τ γ u - amplitude σ δ v) p.1.toNNReal ω p.2‖ₑ ^ (2:ℝ) *
    energy T p.1 ^ (2:ℝ) ∂Clock.spaceTime T

theorem error_zero {ω : Ω}
    (h : ∀ᵐ p : ℝ × ℝ ∂Clock.spaceTime T,
      amplitude τ γ u p.1.toNNReal ω p.2 = amplitude σ δ v p.1.toNNReal ω p.2) :
    error T τ σ γ δ u v ω = 0 := by
  unfold error
  refine (lintegral_congr_ae (g:=fun _ => (0:ℝ≥0∞)) ?_).trans lintegral_zero_fun
  filter_upwards [h] with p hp
  simp [hp]

theorem energy_le (T : ℝ≥0) (s : ℝ) : energy T s ≤ energy T 0 := by
  unfold energy
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  simp

theorem error_le (T : ℝ≥0) (τ σ : Ω → ℝ≥0) (γ δ : ℝ)
    (u v : Paths.Field Ω) (ω : Ω) :
    error T τ σ γ δ u v ω ≤
      (∫⁻ p : ℝ × ℝ, ‖(amplitude τ γ u - amplitude σ δ v) p.1.toNNReal ω p.2‖ₑ ^ (2:ℝ)
        ∂Clock.spaceTime T) * energy T 0 ^ (2:ℝ) := by
  have hne : energy T 0 ^ (2:ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  rw [← lintegral_mul_const' _ _ hne]
  exact lintegral_mono fun p => mul_le_mul_right
    (ENNReal.rpow_le_rpow (energy_le T p.1) (by norm_num : (0:ℝ) ≤ 2)) _

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]

theorem error_clock (p : Tail.Pred F (input T τ γ u)) (q : Tail.Pred F (input T σ δ v))
    (ω : Ω) :
    Tail.clock 2 0 T (input T τ γ u - input T σ δ v) ω = error T τ σ γ δ u v ω := by
  have pq : Tail.Pred F (input T τ γ u - input T σ δ v) := Measurable.sub p q
  rw [Tail.prod_clock pq]
  exact lintegral_congr (difference_energy T τ σ γ δ u v ω)

variable {a : Stable.Index} {D : Stable.MarkedPRM a P F} {n : ℕ} {hn : 0 < n}
    {M J : ℝ≥0 → Ω → Conv.Space} {W W' : WhiteNoise P F}
    {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω}

theorem from_white_field (D : Stable.MarkedPRM a P F) (hn : 0 < n)
    (h : Gaussian.WeakSolution W γ μ X u)
    (hs : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (T : ℝ≥0) :
    Law n P F (noise D hn) (count D hn) ∧
    ∃ M, HilbertRead n P (noise D hn) Conv.basis (input T τ γ u) T M ∧
      Noise.Estimates P F M (input T τ γ u) T 2 1 6400 ∧
      ∀ J, HilbertRead n P (noise D hn) Conv.basis (input T τ γ u) T J →
        ∀ᵐ ω ∂P, ∀ t, M t ω = J t ω := by
  have p := stopped_pred (Conv.integrand_pred h.paths.predictable T γ) hs
  have f := actual_finite h.paths.predictable (a:=2) (γ:=γ) (by norm_num) τ h.global_clock T
  obtain ⟨law,M,_,hr,he,hu⟩ := construct Conv.basis D hn p f
  exact ⟨law,M,hr,he,hu⟩

theorem from_white_replacement (h : Gaussian.WeakSolution W γ μ X u)
    (k : Gaussian.WeakSolution W' δ ν Y v)
    (hs : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hs' : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)))
    (i : HilbertRead n P (noise D hn) Conv.basis (input T τ γ u) T M)
    (j : HilbertRead n P (noise D hn) Conv.basis (input T σ δ v) T J)
    {l : ℝ} (hl : 0 < l) (d : ℝ≥0∞) :
    P {ω | ENNReal.ofReal l < Tail.maximum 0 T (M-J) ω} ≤
      3200 * (d / ENNReal.ofReal (l^2) + P {ω | d < error T τ σ γ δ u v ω}) := by
  have p : Tail.Pred F (input T τ γ u) :=
    stopped_pred (Conv.integrand_pred h.paths.predictable T γ) hs
  have q : Tail.Pred F (input T σ δ v) :=
    stopped_pred (Conv.integrand_pred k.paths.predictable T δ) hs'
  have f := actual_finite h.paths.predictable (a:=2) (γ:=γ) (by norm_num) τ h.global_clock T
  have g := actual_finite k.paths.predictable (a:=2) (γ:=δ) (by norm_num) σ k.global_clock T
  have he := replaced (r:=0) p q f g i j hl d
  simp_rw [error_clock p q] at he
  exact he

end SHEG14.Physical
