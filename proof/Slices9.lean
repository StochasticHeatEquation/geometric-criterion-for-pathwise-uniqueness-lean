import End9
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

-- Push a section identity along the coordinate chart into the common product measure.
theorem section_transfer {Z : Type*} [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z} [SFinite ν] [SFinite ξ]
    {e : Y × Z → X} (he : MeasurePreserving e (ν.prod ξ) μ)
    {u v : X → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (s : ∀ᵐ y ∂ν, (∫ t, u (e (y,t)) ∂ξ) = ∫ t, v (e (y,t)) ∂ξ) :
    (∫ x, u x ∂μ) = ∫ x, v x ∂μ := by
  have em (w : X → ℝ) (hw : Integrable w μ) :
      (∫ x, w x ∂μ) = ∫ y, (∫ t, w (e (y,t)) ∂ξ) ∂ν := by
    have hw' : Integrable w (Measure.map e (ν.prod ξ)) := he.map_eq.symm ▸ hw
    rw [← he.map_eq,integral_map he.measurable.aemeasurable hw'.aestronglyMeasurable]
    exact integral_prod _ (hw'.comp_measurable he.measurable)
  rw [em u hu,em v hv]
  exact integral_congr_ae s

variable {a b : ℝ}
theorem scale_slice (hab : a ≤ b) (p : Prop) [Decidable p] (σ : ℝ)
    (φ dφ Ψ dΨ : ℝ → ℝ)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt φ (dφ t) t)
    (hg : ∀ t ∈ uIcc a b, HasDerivAt Ψ (dΨ t) t)
    (hi : IntervalIntegrable dφ volume a b) (hj : IntervalIntegrable dΨ volume a b)
    (ha : φ a = 0) (hb : φ b = 0) :
    (∫ t in Ioc a b, (if p then φ t+t*dφ t+σ*φ t else 0)*Ψ t) =
      ∫ t in Ioc a b, (if p then φ t else 0)*(-t*dΨ t+σ*Ψ t) := by
  by_cases h : p
  · simp only [h,ite_true]
    have hφ : ContinuousOn φ (uIcc a b) := HasDerivAt.continuousOn hf
    have hΨ : ContinuousOn Ψ (uIcc a b) := HasDerivAt.continuousOn hg
    have hprod : IntervalIntegrable (fun t => -(t*φ t*dΨ t)) volume a b :=
      (hj.continuousOn_mul (continuousOn_id.mul hφ)).neg
    have hh : IntervalIntegrable (fun t => (φ t+t*dφ t)*Ψ t) volume a b :=
      (hφ.intervalIntegrable.add (hi.continuousOn_mul continuousOn_id)).mul_continuousOn hΨ
    have hm : IntervalIntegrable (fun t => σ*φ t*Ψ t) volume a b :=
      ((continuousOn_const.mul hφ).mul hΨ).intervalIntegrable
    have eq (t : ℝ) : φ t*(-t*dΨ t+σ*Ψ t) = -(t*φ t*dΨ t)+σ*φ t*Ψ t := by ring
    simp_rw [eq,add_mul]
    rw [← intervalIntegral.integral_of_le hab,← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_add _ hm,intervalIntegral.integral_add hprod hm,
      move_scale hf hg hi hj ha hb]
    · simp only [add_mul]
    · simpa only [add_mul] using hh
  simp [h]

theorem space_slice (hab : a ≤ b) (p : Prop) [Decidable p] (h : ℝ)
    (φ dφ ddφ H dH ddH : ℝ → ℝ)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt φ (dφ t) t)
    (hf' : ∀ t ∈ uIcc a b, HasDerivAt dφ (ddφ t) t)
    (hg : ∀ t ∈ uIcc a b, HasDerivAt H (dH t) t)
    (hg' : ∀ t ∈ uIcc a b, HasDerivAt dH (ddH t) t)
    (hi : IntervalIntegrable ddφ volume a b) (hj : IntervalIntegrable ddH volume a b)
    (ha : φ a = 0) (hb : φ b = 0) (ha' : dφ a = 0) (hb' : dφ b = 0) :
    (∫ t in Ioc a b, (if p then -h/2*ddφ t else 0)*H t) =
      ∫ t in Ioc a b, (if p then φ t else 0)*(-h/2*ddH t) := by
  by_cases hp : p
  · have e := move_space hf hf' hg hg' hi hj ha hb ha' hb'
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab] at e
    simp only [hp,ite_true,mul_assoc,mul_left_comm (φ _) (-h/2),integral_const_mul,e]
  simp [hp]

theorem time_slice (ν : Measure Ω) [IsProbabilityMeasure ν]
    {T : ℝ} (hT : 0 ≤ T) (h : ℝ) (τ : Ω → ℝ)
    (φ dφ : ℝ → ℝ) (F G : ℝ → Ω → ℝ)
    (d : ∀ t ∈ Icc 0 T, HasDerivAt φ (dφ t) t) (z0 : φ 0 = 0) (zt : φ T = 0)
    (hi : Integrable dφ (clockVol T))
    (hg : Integrable (Function.uncurry (gate τ G)) ((clockVol T).prod ν))
    (st : ∀ t ∈ Ioc 0 T, (∫ o, F (min t (τ o)) o ∂ν) - (∫ o, F 0 o ∂ν) =
      ∫ o, (∫ s in Ioc 0 (min t (τ o)), G s o) ∂ν) :
    (∫ t, (∫ o, -h*dφ t * F (min t (τ o)) o ∂ν) ∂clockVol T) =
      ∫ t, (∫ o, (if t < τ o then φ t else 0)*(h*G t o) ∂ν) ∂clockVol T := by
  have e (t : ℝ) (o : Ω) :
      (if t < τ o then φ t else 0)*(h*G t o) = h*(φ t*gate τ G t o) := by
    unfold gate
    split <;> ring
  simp_rw [e,mul_assoc,integral_const_mul]
  rw [stopped_time_ibp ν hT τ φ dφ F G d z0 zt hi hg st]
  ring
#print axioms section_transfer
#print axioms scale_slice
#print axioms space_slice
#print axioms time_slice
end Gen.Par
