import Unified.Local16.HitOscillationOriginal14
import DotBias6.Sequence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16 Unified.Local16.Window05

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {γ α : ℝ} {L : ClockRoot.Driver P F α} {c : SHEClosed.Conditional.Scheme α} {d : ℝ}

/-- Actual same-driver regularized mass likelihood, with the true càdlàg
physical paths. This is the precise input to the original L28 maximal bound. -/
theorem sampling_ratio_data (hX : SchemePath L c γ μ X u) (hY : SchemePath L c γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ)-(ν.mass:ℝ)=d) :
    Martingale (ratio X Y d) F P ∧ (∀ᵐ ω ∂P, ∀ t, 0 ≤ ratio X Y d t ω) ∧
      (∀ᵐ ω ∂P, IsCadlag (fun t => ratio X Y d t ω)) ∧
      (∀ᵐ ω ∂P, ratio X Y d 0 ω = 1) := by
  obtain ⟨_,_,hx⟩ := original_inputs hX
  obtain ⟨_,_,hy⟩ := original_inputs hY
  refine ⟨sampling_ratio_martingale hX hY d,ratio_nonneg ho hd,?_,?_⟩
  · have h := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω:=ℝ))
    filter_upwards [hx.cadlag,hy.cadlag] with ω hw hv
    exact ((hw.continuous_comp h).sub (hv.continuous_comp h)).continuous_comp
      (continuous_id.div_const d)
  · filter_upwards [hx.initial,hy.initial] with ω hw hv
    rw [ratio,massDifference,hw,hv,he,div_self hd.ne']

theorem ratio_mul_initial_mass (hd : 0 < d) (t : ℝ≥0) (ω : Ω) :
    d * ratio X Y d t ω = massDifference X Y ω t := by
  unfold ratio
  field_simp

def badMassEvent (X Y : Paths.Process Ω) (η : ℝ) : Set Ω :=
  {ω | ∃ t ≤ (2:ℝ≥0), η < massDifference X Y ω t}

def badMassError (P : Measure Ω) (X Y : Paths.Process Ω) (d η : ℝ) : ℝ :=
  (Bias.law P (ratio X Y d) 2).real (badMassEvent X Y η)

theorem badMassError_nonneg (η : ℝ) : 0 ≤ badMassError P X Y d η := measureReal_nonneg

theorem badMassError_eq (hX : SchemePath L c γ μ X u) (hY : SchemePath L c γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ)-(ν.mass:ℝ)=d) (η : ℝ) :
    Bias.law P (ratio X Y d) 2 (badMassEvent X Y η) =
      ENNReal.ofReal (badMassError P X Y d η) := by
  letI := (sampling_bias_data hX hY ho hd he).1
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

theorem sampling_bad_mass_bound (hX : SchemePath L c γ μ X u)
    (hY : SchemePath L c γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ)-(ν.mass:ℝ)=d) {G K l η : ℝ}
    (hG : (∫ ω, min K (Real.log (ratio X Y d 2 ω)) ∂Bias.law P (ratio X Y d) 2) < G)
    (hl : 0 < l) (hlK : l+1 ≤ K) (hdη : d*Real.exp l ≤ η) :
    badMassError P X Y d η ≤ (G+1/Real.exp 1)/l := by
  obtain ⟨hm,hn,hc,h0⟩ := sampling_ratio_data hX hY ho hd he
  have h := DotBias6.maximal_likelihood hm hn hc h0 hG hl hlK hd hdη
  simpa only [badMassError,badMassEvent,ratio_mul_initial_mass (X:=X) (Y:=Y) hd] using h

/-- Original L28 low entropy, applied separately to every member of the
actual same-driving sequence, gives the exact exceptional set in the
original oscillation lemma. No generic mass event or endpoint is substituted. -/
theorem sampling_bad_mass_tendsto {Ωn : ℕ → Type*}
    [mn : ∀ n, MeasurableSpace (Ωn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {Xn Yn : ∀ n, Paths.Process (Ωn n)} {un wn : ∀ n, Paths.Field (Ωn n)}
    {μn νn : ℕ → FiniteMeasure ℝ}
    {Ln : ∀ n, ClockRoot.Driver (Pn n) (Fn n) α}
    {cn : ℕ → SHEClosed.Conditional.Scheme α} {dn kn : ℕ → ℝ}
    (hX : ∀ n, SchemePath (Ln n) (cn n) γ (μn n) (Xn n) (un n))
    (hY : ∀ n, SchemePath (Ln n) (cn n) γ (νn n) (Yn n) (wn n))
    (ho : ∀ n, ∀ᵐ ω ∂Pn n, ∀ t, (Yn n t ω : Measure ℝ) ≤ (Xn n t ω : Measure ℝ))
    (hd : ∀ n, 0 < dn n) (he : ∀ n, ((μn n).mass:ℝ)-((νn n).mass:ℝ)=dn n)
    (hd0 : Tendsto dn atTop (𝓝 0)) (hk : Tendsto kn atTop atTop) {G η : ℝ}
    (hG : ∀ n, (∫ ω, min (kn n) (Real.log (ratio (Xn n) (Yn n) (dn n) 2 ω))
      ∂Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2) < G)
    (hη : 0 < η) :
    Tendsto (fun n => badMassError (Pn n) (Xn n) (Yn n) (dn n) η) atTop (𝓝 0) := by
  have h (n : ℕ) := sampling_ratio_data (hX n) (hY n) (ho n) (hd n) (he n)
  have ht := DotBias6.maximal_mass_tendsto (fun n => (h n).1) (fun n => (h n).2.1)
    (fun n => (h n).2.2.1) (fun n => (h n).2.2.2) hG hk hd hd0 hη
  convert ht using 1
  funext n
  simp only [badMassError,badMassEvent,ratio_mul_initial_mass (X:=Xn n) (Y:=Yn n) (hd n)]

#print axioms sampling_ratio_data
#print axioms ratio_mul_initial_mass
#print axioms badMassError_eq
#print axioms sampling_bad_mass_bound
#print axioms sampling_bad_mass_tendsto
end SHEG14.FirstHit
