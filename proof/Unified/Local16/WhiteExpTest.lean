import Unified.Local16.WhiteExpTestSpace

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Theory05.Walsh
open Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {γ N B D b K L : ℝ} {δ : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
  {u : Paths.Field Ω} {A f : ℝ → ℝ} {φ ψ : Mild.Family}
variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  {W : WhiteNoise P F}

section
variable [IsProbabilityMeasure Q] [F.IsComplete Q] {V : WhiteNoise Q F}

def WhiteFormula (V : WhiteNoise Q F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (A : ℝ → ℝ) (N : ℝ) (δ : ℝ≥0)
    (D K L b : ℝ) (f : ℝ → ℝ) : Prop :=
  let φ := whitePhi δ A f
  let H := Gaussian.integrand γ u (onTime δ φ)
  (∀ s ∈ Icc (0:ℝ) (δ:ℝ), ∀ x, |φ s x| + |deriv (φ s) x| +
      |Mild.spaceDeriv φ s x| ≤ Control.jetCost K L b * heatKernel (D/3) x) ∧
  ∃ (ph : PredictableField F H) (lh : LocallySquareIntegrable Q H),
    ∀ᵐ w ∂Q,
      IntegrableOn (fun s : ℝ => pair (X s.toNNReal w) (spaceDeriv φ s))
        (Ioc (0:ℝ) δ) volume ∧
      Integrable (whiteHigh A φ u N w) (slab δ) ∧
      pair (X δ w) f - pair μ (fun x => Real.exp (A x) * f x) =
        1/2 * (∫ s in Ioc (0:ℝ) δ, pair (X s.toNNReal w) (spaceDeriv φ s)) -
        (δ:ℝ)⁻¹ * (∫ s in Ioc (0:ℝ) δ, ∫ y, whiteHigh A φ u N w (s,y)) +
        Real.sqrt 2 * localIntegral V ph lh δ w

theorem white_exponential_test_of_shift (sol : Gaussian.Solution W γ μ X u)
    (reg : ContinuousEnergy F P) (hQ : Q ≪ P)
    (hv : V.value = Noise.value W (kernel A u γ N δ))
    (hd : 0 < δ) (hD : D = 32 ∨ D = 128)
    (ha : ContDiff ℝ ∞ A) (hs : HasCompactSupport A) (hA : ∀ x, |A x| ≤ K)
    (hL : 0 ≤ L) (h₁ : ∀ x, |deriv A x| ≤ L) (h₂ : ∀ x, |deriv (deriv A) x| ≤ L)
    (hf : ContDiff ℝ ∞ f) (hb : 0 ≤ b)
    (henv : ∀ x, |f x| + |deriv f x| + |deriv (deriv f) x| ≤ b * heatKernel (D/3) x) :
    WhiteFormula V γ μ X u A N δ D K L b f := by
  obtain ⟨⟨C,hC⟩,hjet⟩ := white_profile hd hD ha hs hA hL h₁ h₂ hf hb henv
  obtain ⟨ph,lh,he⟩ := white_time_test sol reg hQ hv ha.continuous hs hC
  refine ⟨hjet,ph,lh,?_⟩
  let φ := whitePhi δ A f
  have hpath := Theory05.Walsh.Shift.paths hQ sol.paths
  have hδ : (δ:ℝ) ≠ 0 := (NNReal.coe_pos.mpr hd).ne'
  have h₀ : φ 0 = fun x => Real.exp (A x) * f x := by
    funext x
    simp [φ,whitePhi]
  have ht : φ δ = f := by
    funext x
    simp [φ,whitePhi,hδ]
  filter_upwards [he,current_pair hpath δ,whiteFull_int hpath ha.continuous hA hC]
    with w hw hp hi
  obtain ⟨hr,hlow,heq⟩ := hw
  let J := whiteFull A φ u w
  let G := whiteAdded A u N δ φ w
  let U := whiteHigh A φ u N w
  let R := fun s : ℝ => pair (X s.toNNReal w) (spaceDeriv φ s)
  let T := volume.restrict (Ioc (0:ℝ) (δ:ℝ))
  have hu : U = fun z => J z - (δ:ℝ) * G z := funext (whiteHigh_split hd A φ u N w)
  have iJ : Integrable J (T.prod volume) := hi
  have iG : Integrable G (T.prod volume) := hlow
  have iu : Integrable U (T.prod volume) := by
    rw [hu]
    exact iJ.sub (iG.const_mul _)
  have hdt := white_dt_pair hp A f
  have idt : Integrable (fun s : ℝ => pair (X s.toNNReal w) (whiteDt δ A f s)) T :=
    (iJ.integral_prod_left.const_mul (-(δ:ℝ)⁻¹)).congr hdt.symm
  have ir : Integrable R T := by
    have hir : Integrable (fun s : ℝ => 1/2 * R s + pair (X s.toNNReal w) (whiteDt δ A f s)) T := hr
    refine ((hir.sub idt).const_mul 2).congr ?_
    filter_upwards with s
    change 2 * (1/2 * R s + pair (X s.toNNReal w) (whiteDt δ A f s) -
      pair (X s.toNNReal w) (whiteDt δ A f s)) = R s
    ring
  refine ⟨ir,iu,?_⟩
  have hedt : (∫ s, pair (X s.toNNReal w) (whiteDt δ A f s) ∂T) =
      -(δ:ℝ)⁻¹ * ∫ z, J z ∂slab δ := by
    rw [integral_congr_ae hdt,integral_const_mul]
    exact congrArg (fun x => -(δ:ℝ)⁻¹ * x) (integral_prod J iJ).symm
  have hehigh : (∫ s in Ioc (0:ℝ) δ, ∫ y, U (s,y)) =
      (∫ z, J z ∂slab δ) - (δ:ℝ) * ∫ z, G z ∂slab δ := by
    refine (integral_prod U iu).symm.trans ?_
    rw [hu,integral_sub iJ (iG.const_mul _),integral_const_mul]
    rfl
  change pair (X δ w) (φ δ) = pair μ (φ 0) +
    (∫ s, 1/2 * R s + pair (X s.toNNReal w) (whiteDt δ A f s) ∂T) +
    (∫ z, G z ∂slab δ) + _ at heq
  rw [ht,h₀,integral_add (ir.const_mul _) idt,integral_const_mul,hedt] at heq
  rw [heq]
  change _ = 1/2 * (∫ s, R s ∂T) - (δ:ℝ)⁻¹ * (∫ s in Ioc (0:ℝ) δ, ∫ y, U (s,y)) + _
  rw [hehigh]
  rw [mul_sub,← mul_assoc (δ:ℝ)⁻¹ (δ:ℝ),inv_mul_cancel₀ hδ,one_mul]
  ring

end

/-- The single tilted law and noise are chosen before the physical tests. -/
theorem white_exponential_test (W : WhiteNoise P F) (sc : Scalar W)
    (reg : ContinuousEnergy F P) (sol : Gaussian.Solution W γ μ X u)
    (hd : δ ∈ Ioo (0:ℝ≥0) 1) (_hN : 0 < N)
    (ha : ContDiff ℝ ∞ A) (hs : HasCompactSupport A) :
    let κ := kernel A u γ N δ
    let pk := kernel_pred ha.continuous.measurable sol.paths.predictable γ N δ
    let lk := kernel_local P ha.continuous hs u sol.admissible.2.le N δ
    let Q := law P (likelihood W pk lk δ)
    ∃ _hq : IsProbabilityMeasure Q, Q ≪ P ∧ P ≪ Q ∧
      ∃ _hc : F.IsComplete Q, Paths.PathData Q F 2 μ X u ∧
      ∃ V : WhiteNoise Q F, V.value = Noise.value W κ ∧
        ∀ (D K L b : ℝ) (f : ℝ → ℝ), (D = 32 ∨ D = 128) →
          (∀ x, |A x| ≤ K) → 0 ≤ L →
          (∀ x, |deriv A x| ≤ L) → (∀ x, |deriv (deriv A) x| ≤ L) →
          ContDiff ℝ ∞ f → 0 ≤ b →
          (∀ x, |f x| + |deriv f x| + |deriv (deriv f) x| ≤ b * heatKernel (D/3) x) →
          WhiteFormula V γ μ X u A N δ D K L b f := by
  obtain ⟨_,_,hq,hQ,hP,hc,paths,V,hv,_⟩ := short_weak W sc reg sol ha.continuous hs N δ
  refine ⟨hq,hQ,hP,hc,paths,V,hv,?_⟩
  intro D K L b f hD hA hL h₁ h₂ hf hb henv
  exact white_exponential_test_of_shift sol reg hQ hv hd.1 hD ha hs hA hL h₁ h₂ hf hb henv

end Unified.Local16
