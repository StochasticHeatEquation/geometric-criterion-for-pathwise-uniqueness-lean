import NativeRecord

/-! Same original plane Poisson integral, including k = 1. -/

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace.Group08
open Limit Driven Stable SheTheorem Group17.StableArray
open SHEUnified.K2.FilteredPlane

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {v : Paths.Field Ω} {γ : ℝ} {k : ℕ → ℕ}
    {Z : Ω → Space} {X : ∀ n, Ωn n → Space} {u : ∀ n, Paths.Field (Ωn n)}

/-- The only input convergence concerns the original pair. In particular
there is no equation, representation on an auxiliary space, or convergence
of stochastic integrals in the hypotheses of this theorem. -/
theorem positive_native_encoded (W : WhiteNoise P F)
    (D : ∀ n, Raw (Pn n) (Fn n) (k n))
    (hk0 : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω => (X n ω,(D n).sheet ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      Realized P F 2 (amplitude b γ v) hw.noise ∧
      ApproxLaw Pn P X Z (fun n => (D n).array) (packWhite ∘ whiteSheet W)
        (fun n => nativeIntegral (D n) b γ (u n)) hw.noise := by
  have h : Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  have loc := represented_local coords hz hv
  obtain ⟨hw,hi⟩ := realized_white W b hg hg' hv loc
  refine ⟨hw,hi,?_⟩
  intro T _ g hgood ht
  have l : TendstoInDistribution (fun n ω => (X n ω,(D n).array ω)) atTop
      (fun ω => (Z ω,packWhite (whiteSheet W ω))) Pn P := encode_law packWhite_cont law
  have est := fun n => nativeEstimate (D n) (hk0 n) b h (hu n) (hx n) T g hgood ht
  refine transport l (fun n => (est n).1)
    ((hw.noise_adapted hgood T).mono (F.le _) le_rfl).aemeasurable
    gridIndex b h hgood coords T hk ?_ ?_
  · intro ε hε η hη
    obtain ⟨d,hd,hmod⟩ := modulus_small (zero_lt_one.trans h.lower)
      (by norm_num : (2:ℝ≥0∞) ≠ ∞) hε hη
    exact ⟨d,hd,fun n => (est n).2 ε hε η d hmod⟩
  · intro ε hε η hη
    obtain ⟨d,hd,h1,hmod⟩ := white_small hε hη
    exact ⟨d,hd,change_paths b γ g coords hz hv (Or.inr ⟨rfl,rfl⟩)
      (white_accurate b h hv hw (white_record_full W) hgood T hε h1 hmod)⟩

/-- Full product law at every bounded Borel multiplier, in the unencoded
sheet of the original rational rectangle reads. -/
theorem positive_native_integral (W : WhiteNoise P F)
    (D : ∀ n, Raw (Pn n) (Fn n) (k n))
    (hk0 : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω => (X n ω,(D n).sheet ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      FullLaw Pn P X Z (fun n => (D n).sheet) (whiteSheet W)
        (fun n => nativeIntegral (D n) b γ (u n)) hw.noise := by
  obtain ⟨hw,_,ha⟩ := positive_native_encoded W D hk0 hk b hg hg' hu hx hv hz law
  refine ⟨hw,?_⟩
  exact decode_law (e := packWhite) (d := Prod.fst ∘ unpack)
    (continuous_fst.comp unpack_cont) sheet_unpack ha

/-- The V8 approximating-integral statement with Q_T = (0,T) × ℝ. -/
theorem positive_native_on_Q (W : WhiteNoise P F)
    (D : ∀ n, Raw (Pn n) (Fn n) (k n))
    (hk0 : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω => (X n ω,(D n).sheet ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      ∀ T : ℕ, 0 < T → ∀ g : QT T → ℝ, Measurable g → Bornology.IsBounded (range g) →
        TendstoInDistribution
          (fun n ω => ((X n ω,(D n).sheet ω),nativeIntegral (D n) b γ (u n) (zeroTest g) ω))
          atTop (fun ω => ((Z ω,whiteSheet W ω),hw.noise T (zeroTest g) ω)) Pn P := by
  obtain ⟨hw,ha⟩ := positive_native_integral W D hk0 hk b hg hg' hu hx hv hz law
  exact ⟨hw,fun _ ht g hm hb => ha.integral_on_Q ht g hm hb⟩

end SHEClosed.Actual.PathSpace.Group08
end
