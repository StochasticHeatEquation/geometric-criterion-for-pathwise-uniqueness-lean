import Actual.WalshRisk
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open SheTheorem Stable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {v : Paths.Field Ω} {a γ : ℝ} {g : Test} {N K m : ℕ} {c : Node}
variable [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {H G : ℝ≥0 → Ω → ℝ → ℝ} {T : ℝ≥0} {idx : Record} {A : Ω → ArrayR}


theorem white_accurate [F.IsComplete P] [F.IsRightContinuous]
    (b : Scheme 2) (h : Admissible 2 γ) (hv : Paths.PredictableField F.predictable v)
    (hw : Gaussian.Multiplier W 1 (amplitude b γ v)) (ha : WhiteRecord W idx A)
    (hg : Good g) (N : ℕ) {ε : ℝ} (he : 0 < ε) {η d : ℝ≥0∞}
    (hd : d ≤ 1) (hd' : whiteModulus ε d ≤ η) :
    Accurate P idx b γ g (slices v) N id A (hw.noise N g) (target b γ g (slices v)) ε η d := by
  let f := target b γ g (slices v)
  have hfield : Gaussian.integrand 1 (amplitude b γ v) g = sample f := by
    funext s ω x
    cases b <;> simp [sample,f,Gaussian.integrand,amplitude,target,finalValue,slices]
  have hp : PredictableField F (sample f) := hfield ▸ Gaussian.predictable_integrand hw.predictable 1 hg.1
  have hl : LocallySquareIntegrable P (sample f) := hfield ▸ hw.testLocal hg
  have hnoise : hw.noise N g = fun ω => Real.sqrt 2 * localIntegral W hp hl N ω := by
    funext ω
    simp only [Gaussian.Multiplier.noise,dite_eq_left hg]
    congr 2
  intro K m hm
  rw [hnoise]
  exact (white_risk W (target_borel b h hg hv) (fun _ => simple_meas ..)
    hp hl (eval_proxy ha b h hg hv N K m) hd hm he).trans hd'

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)]
variable {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {u : ∀ n, Paths.Field (Ωn n)} {δ : Index}
    {E' : Type*} [MeasurableSpace E'] [MetricSpace E'] [SecondCountableTopology E'] [BorelSpace E']
    {r : E' → ℝ≥0 → ℝ → ℝ≥0} {Xn : ∀ n, Ωn n → E'} {Z : Ω → E'} {k : ℕ → ℕ}
    {Dn : ∀ n, Ωn n → ArrayR}

theorem gaussian_approx [F.IsComplete P] [F.IsRightContinuous]
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (h : Admissible 2 γ)
    (hr : Coords r) (hx : ∀ n, represents (Pn n) r (Xn n) (u n))
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    (hd : ∀ n, Recorded (Pn n) idx (Dn n) (fun ω => select (atomic δ (hp n)) ((B n).N ω))
      (select (atomic δ (hp n)) (intensity δ)))
    (hz : represents P r Z v) (hv : Paths.PredictableField F.predictable v)
    (ha : WhiteRecord W idx A) (hw : Gaussian.Multiplier W 1 (amplitude b γ v))
    (law : TendstoInDistribution (fun n ω => (Xn n ω,Dn n ω)) atTop (fun ω => (Z ω,A ω)) Pn P) :
    ApproxLaw Pn P Xn Z Dn A (fun n => pre (B n) (atomic δ (hp n)) b γ (u n)) hw.noise := by
  refine law_of_accurate (B:=B) (fun n => atomic δ (hp n)) (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    (fun n => atomic_scale δ (hp n)) hk b h hr hx hu hd law
    (fun N g hg => (hw.noise_adapted hg N).mono (F.le _) le_rfl) ?_
  intro N g hg ε he η hη
  obtain ⟨d,hd,h1,ht⟩ := white_small he hη
  exact ⟨d,hd,change_paths b γ g hr hz hv (Or.inr ⟨rfl,rfl⟩)
    (white_accurate b h hv hw ha hg N he h1 ht)⟩

end SHEClosed.Actual.Limit
