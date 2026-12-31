import K3UniformShort
import Actual.FullSolution
import Unified.Local18.SolutionZero

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Theory12.HAP CriticalGeometry
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.K3.Fixed
open White Cut Zoom Unified.Stable Unified.Theory10 Group13.Band
open Unified.Local19 Theory05.Walsh Theory05.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {f : AbsorptionSign.Test} {r δ : ℝ≥0} {E : Set Ω}

open Unified.Theory06.Vague Physical SHEClosed.Actual.Regularity
variable {γ ε M : ℝ} {A : Set (ℝ → ℝ)}

variable {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
theorem white_null {W : WhiteNoise P F} (h : Gaussian.WeakSolution W γ μ X u)
    (hz : μ = 0) : ∀ᵐ w ∂P, ∀ t, X t w = 0 := by
  have p := gaussian_paths h
  have s : Unified.Shift.WhiteStart W γ (fun _ => μ) X u := by
    refine ⟨⟨h.admissible,⟨p.adapted,p.initial,p.cadlag,p.gaussian,p.predictable,p.leftDensity⟩,?_⟩,p.fixed⟩
    intro f hf
    obtain ⟨hi,hl,he⟩ := h.equation f hf
    exact ⟨hl,he.mono fun _ hw => ⟨hi,hw⟩⟩
  exact (Local18.white_zero_start s).mono fun _ hw => hw hz

theorem jump_null {a : Index} {D : MarkedPRM a P F} (h : LocalWeakSolution D γ μ X u)
    (hz : μ = 0) : ∀ᵐ w ∂P, ∀ t, X t w = 0 := by
  have p := stable_paths h
  have s : Unified.Shift.JumpStart D γ (fun _ => μ) X u := by
    refine ⟨⟨h.admissible,⟨p.adapted,p.initial,p.cadlag,p.gaussian,p.predictable,p.leftDensity⟩,?_⟩,p.fixed⟩
    intro f hf
    obtain ⟨hi,I,hI,he⟩ := h.equation f hf
    exact ⟨I,hI,he.mono fun _ hw => ⟨hi,hw⟩⟩
  exact (Local18.jump_zero_start s).mono fun _ hw => hw hz

theorem target_null {g : ℝ → ℝ} (i : Integrable g) (n : 0 ≤ᵐ[volume] g)
    (he : (0:Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g y)))
    (hf : ∀ x, 0 ≤ f x) (hg : γ < 1) (ψ : ℝ → ℝ) :
    (∫ x, ψ x * transform γ f g x) = 0 := by
  have h := congrArg (fun ν : Measure ℝ => ν univ) he
  simp only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,Measure.coe_zero,
    Pi.zero_apply] at h
  have e : (∫ x, g x) = 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae n i.aestronglyMeasurable,← h]
    rfl
  have gz := (integral_eq_zero_iff_of_nonneg_ae n i).mp e
  apply integral_eq_zero_of_ae
  filter_upwards [gz,n] with x hx hn
  have lt := sub_pos.mpr hg
  have v := absorb_le lt (mul_nonneg lt.le (hf x)) hn
  have z : transform γ f g x = 0 := le_antisymm (v.2.trans_eq hx) v.1
  simp [z]

theorem null_bounds {Q : Measure Ω} {g : Ω → ℝ → ℝ} {k d R τ : ℝ}
    (hp : Q ≪ P) (hz : ∀ᵐ w ∂P, ∀ t, X t w = 0)
    (ag : ∀ᵐ w ∂P, Integrable (g w) ∧ 0 ≤ᵐ[volume] g w ∧
      (X r w : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g w y)))
    (hf : ∀ x, 0 ≤ f x) (hg : γ < 1) {ψ : ℝ → ℝ} (cp : Continuous ψ)
    (hd : (δ:ℝ) ∈ Ioc (0:ℝ) (1/2)) (e : (δ:ℝ) = d) (rp : 0 < R)
    (he : 0 < ε) (ht : 0 < τ) :
    Q.real {w |
      ε ≤ |(∫ x, ψ x ∂(X (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g w) x| ∨
      ε ≤ |(∫ x, ψ x ∂(zoomState (X (r+δ) w) (1-d) k 0 : Measure ℝ)) -
        ∫ x, ψ x * transform γ f (g w) x|} < τ ∧
    Q.real {w | R < zoomY δ k (X (r+δ) w)} < τ := by
  have null {B : Set Ω} (h : ∀ᵐ w ∂Q, w ∉ B) : Q.real B = 0 := by
    have z : Q B = 0 := by simpa using ae_iff.mp h
    rw [measureReal_def,z,ENNReal.toReal_zero]
  have dz : d < 1 := by linarith [hd.2]
  constructor
  · refine lt_of_eq_of_lt (show _ = (0:ℝ) from ?_) ht
    apply null
    filter_upwards [hp.ae_le hz,hp.ae_le ag] with w hw gw
    have eq := gw.2.2
    rw [hw r] at eq
    have a := target_null gw.1 gw.2.1 eq hf hg ψ
    simp only [mem_setOf_eq,hw (r+δ),read_zoom _ dz k cp,a]
    simp [he.not_ge]
  refine lt_of_eq_of_lt (show _ = (0:ℝ) from ?_) ht
  apply null
  filter_upwards [hp.ae_le hz] with w hw
  simp [zoomY_formula hd,hw,heatMoment,rp.le]
#print axioms white_null
#print axioms jump_null
#print axioms target_null
#print axioms null_bounds
end SHEUnified.K3.Fixed