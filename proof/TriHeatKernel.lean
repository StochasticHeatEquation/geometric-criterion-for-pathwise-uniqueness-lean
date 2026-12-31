import TriHeatWeights
import TriHeatCond
import TriHeatPred

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

variable {Λ : Type*} [MeasurableSpace Λ] {R : Measure Λ} [IsProbabilityMeasure R]
    {Δ : Type*} [MeasurableSpace Δ] [StandardBorelSpace Δ]
    {X : Λ → Ω} {Z₁ : Λ → Δ}

theorem pull_ind {Λ : Type*} (f : Λ → Ω) (D : Set Ω) :
    ind (f ⁻¹' D) = ind D ∘ f := by
  funext z
  by_cases hz : f z ∈ D <;> simp [ind,hz]

theorem integrate_ind {C : Set Ω} (hc : MeasurableSet C) (g : Ω → ℝ) :
    (∫ z, ind C z * g z ∂P) = ∫ z in C, g z ∂P := by
  rw [← integral_indicator hc]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ C <;> simp [ind,hz]

theorem kernel_eval [Nonempty Δ] (h : MeasurePreserving X R P)
    (hz : Measurable Z₁) {D : Set Δ} (hd : MeasurableSet D)
    {g : Ω → ℝ} (mg : Measurable g) (ig : Integrable g P) :
    (∫ z, g z * (condDistrib Z₁ X R z).real D ∂P) =
      ∫ z, g (X z) * ind D (Z₁ z) ∂R := by
  have mb := ((condDistrib Z₁ X R).measurable_coe hd).ennreal_toReal
  have iw := (h.integrable_comp mg.aestronglyMeasurable).mpr ig
  have mh : Measurable[m.comap X] (g ∘ X) := mg.comp (Measurable.of_comap_le le_rfl)
  have ev := tilt_eq h.measurable.comap_le (hz hd)
    (condDistrib_ae_eq_condExp (μ:=R) h.measurable hz hd) mh iw
  have hh : (∫ z, g z * (condDistrib Z₁ X R z).real D ∂P) =
      ∫ z, g (X z) * (condDistrib Z₁ X R (X z)).real D ∂R := by
    rw [← h.map_eq]
    exact integral_map h.measurable.aemeasurable (mg.mul mb).aestronglyMeasurable
  rw [hh]
  rw [← integrate_ind (P:=R) (hz hd),pull_ind] at ev
  simpa only [Function.comp_apply,mul_comm] using ev.symm

omit [F.IsRightContinuous] in
theorem kernel_past [Nonempty Δ] (h : MeasurePreserving X R P)
    (hz : Measurable Z₁) {D : Set Δ} (hd : MeasurableSet D)
    {s : ℝ≥0} (pr : ∀ C, MeasurableSet C →
      (∫ z in X ⁻¹' C, ind D (Z₁ z) ∂R) =
      ∫ z, weight P (F s) C (X z) * ind D (Z₁ z) ∂R) :
    Measurable[F s] (fun x => condDistrib Z₁ X R x D) := by
  let b x := (condDistrib Z₁ X R x).real D
  have mb : Measurable b := ((condDistrib Z₁ X R).measurable_coe hd).ennreal_toReal
  have ib : Integrable b P := Integrable.of_bound mb.aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ b x from measureReal_nonneg)]
      exact (measureReal_mono (subset_univ _)).trans (by simp))
  have e : (fun x => condDistrib Z₁ X R x D) = (fun x => ENNReal.ofReal (b x)) :=
    funext fun x => (ofReal_measureReal (μ:=condDistrib Z₁ X R x) (s:=D)).symm
  rw [e]
  refine (tilt_of_all (s:=s) mb ib ?_).ennreal_ofReal
  intro C hc
  rw [← integrate_ind (P:=P) hc b]
  have eq := weight_eq (P:=P) (F.le s) hc
  have hw := kernel_eval h hz hd ((weight_meas P (F s) C).mono (F.le s) le_rfl)
    (integrable_condExp.congr eq.symm)
  have hu := kernel_eval h hz hd (measurable_const.indicator hc)
    ((integrable_const (1:ℝ)).indicator hc)
  refine hu.trans (Eq.trans ?_ hw.symm)
  have hi := integrate_ind (P:=R) (h.measurable hc) (ind D ∘ Z₁)
  rw [pull_ind] at hi
  exact hi.trans (pr C hc)

end SHEUnified.TriHeat
end
