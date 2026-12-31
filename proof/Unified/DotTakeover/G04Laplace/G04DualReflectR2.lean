import Unified.DotTakeover.G04Laplace.G04MomentWindowR2
import Unified.DotTakeover.G04Laplace.G04DualOccAER2
open MeasureTheory Set SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace G04.Dual.CompareBound

/-- Reflection of the original forward-time window to dual time; the
right endpoint is included and no stochastic time change is involved. -/
theorem reflected_window {r t a : ℝ} (hr : 0 ≤ r) :
    QuasiMeasurePreserving (fun z : ℝ × ℝ => (r+t-z.1,z.2))
      ((volume.restrict (Ioc (0:ℝ) (t-a))).prod volume)
      ((volume.restrict (Icc a (r+t))).prod volume) := by
  have hmap : MapsTo (fun z : ℝ => r+t-z) (Ioc (0:ℝ) (t-a)) (Icc a (r+t)) := by
    intro z hz
    exact ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have h := ((volume : Measure ℝ).measurePreserving_sub_left (r+t)).quasiMeasurePreserving.restrict hmap
  exact h.prodMap (QuasiMeasurePreserving.id (volume : Measure ℝ))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}
    {f : ℝ →ᵇ ℝ} {μ : FiniteMeasure ℝ} {v : Paths.Field Ω}
    {J : Ω → List Hit} {α γ ε L B : ℝ} {b : Branch}
variable {S : Type*} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {F₀ : Filtration ℝ≥0 mS} {u : Paths.Field S} {μ₀ : FiniteMeasure ℝ} {X₀ : Paths.Process S}

/-- The genuine cutoff error bound follows from an a.e. moment estimate
on the original forward window, without illicit pointwise evaluation. -/
theorem actual_stopped_gap_from_window {r t a q K : ℝ}
    (h : Lock.Frozen P F f μ X v σ J α γ b ε L B T)
    (hr : 0 ≤ r) (hT : (T:ℝ) = t-a) (hq1 : 1 ≤ q) (hq : b.index < q) (hqα : q < α)
    (hm : ∀ᵐ z ∂(volume.restrict (Icc a (r+t))).prod volume,
        (∫⁻ ξ, (u z.1.toNNReal ξ z.2 : ℝ≥0∞)^q ∂Q) ≤
          ENNReal.ofReal (K*(1+a^(-q/2)*(μ₀.toMeasure.real univ)^q)))
    (w : Ω → S → ℝ × ℝ → ℝ) (hw : ∀ ω ξ p, w ω ξ p ∈ Icc (0:ℝ) 1) :
    (∫⁻ ω, ∫⁻ p, ∫⁻ ξ,
      ENNReal.ofReal (w ω ξ p * (((u (r+t-p.1).toNNReal ξ p.2:ℝ)^b.index) -
        b.symbol ε (u (r+t-p.1).toNNReal ξ p.2))) ∂Q ∂occ α v σ T ω ∂P) ≤
      ENNReal.ofReal (b.gapConst q * ε ^ (q-b.index)) *
        ENNReal.ofReal (K*(1+a^(-q/2)*(μ₀.toMeasure.real univ)^q)) * ENNReal.ofReal B := by
  apply stopped_gap_integral_ae h hq hqα (fun ξ p => (u (r+t-p.1).toNNReal ξ p.2:ℝ))
    w (fun _ _ => NNReal.coe_nonneg _) hw
  rw [hT]
  have he := (reflected_window (t:=t) (a:=a) hr).ae hm
  filter_upwards [he] with p hp
  have eq : ∀ ξ, ENNReal.ofReal ((u (r+t-p.1).toNNReal ξ p.2:ℝ)^q) =
      (u (r+t-p.1).toNNReal ξ p.2:ℝ≥0∞)^q := by
    intro ξ
    rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) (zero_le_one.trans hq1),
      ENNReal.ofReal_coe_nnreal]
  simpa only [eq] using hp

end G04.Dual.CompareBound
#print axioms G04.Dual.CompareBound.reflected_window
#print axioms G04.Dual.CompareBound.actual_stopped_gap_from_window
