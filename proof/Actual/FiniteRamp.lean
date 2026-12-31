import Actual.Horizon

open MeasureTheory Set Unified Unified.Mild Unified.Stable SHEClosed.Joint SHEClosed.Conditional Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual

/-- The finite scheme uses a difference of ordinary integrals. The point
coordinate is (time, location, mark); b below includes the mark. -/
def finiteRead (ν : Measure Point) (b : Point → ℝ) (g : Test) :=
  ∫ z, g (z.1,z.2.1) * b z ∂ν

def finiteAt (ν : Measure Point) (b : Point → ℝ) (f : ℝ →ᵇ ℝ) (t : ℝ) :=
  finiteRead ν b (block 0 t.toNNReal f)

def activeValue (b : Point → ℝ) (f : ℝ →ᵇ ℝ) (T : ℝ≥0) (z : Point) :=
  block 0 T f (z.1,z.2.1) * b z

theorem finite_fubini (ν : Measure Point) [SFinite ν] (b : Point → ℝ) (f : ℝ →ᵇ ℝ) (T : ℝ≥0)
    (hi : Integrable (activeValue b f T) ν) :
    IntegrableOn (finiteAt ν b f) (Ioc 0 (T:ℝ)) ∧
      (∫ t in Ioc (0:ℝ) T, finiteAt ν b f t) = finiteRead ν b (onTime T (ramp T f)) := by
  let e := volume.restrict (Ioc (0:ℝ) T)
  let G := activeValue b f T
  let K := fun (t : ℝ) (z : Point) => (Ici (z.1:ℝ)).indicator (fun _ => G z) t
  have hk : Integrable (Function.uncurry K) (e.prod ν) :=
    (hi.comp_snd e).indicator (measurableSet_le
      (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_snd)) measurable_fst)
  have he : (fun t => ∫ z, K t z ∂ν) =ᵐ[e] finiteAt ν b f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    apply integral_congr_ae
    filter_upwards with z
    have h : z.1 ≤ t.toNNReal ↔ (z.1:ℝ) ≤ t := by
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ ht.1.le]
    have h' : z.1 ≤ T ↔ (z.1:ℝ) ≤ T := NNReal.coe_le_coe.symm
    have ht' := ht.2
    simp only [K,G,activeValue,block,indicator,mem_Ici,mem_Ioc,h,h']
    by_cases hu : (z.1:ℝ) ≤ t
    · simp only [hu,hu.trans ht',and_true,ite_true]
    · simp [hu]
  refine ⟨hk.integral_prod_left.congr he, (integral_congr_ae he.symm).trans ?_⟩
  rw [integral_integral_swap hk]
  apply integral_congr_ae
  filter_upwards with z
  change (∫ t in Ioc (0:ℝ) T, (Ici (z.1:ℝ)).indicator (fun _ => G z) t) = _
  rw [setIntegral_indicator measurableSet_Ici,
    setIntegral_congr_set (ae_eq_set_inter (show Ioc (0:ℝ) (T:ℝ) =ᵐ[volume] Ioc 0 (T:ℝ) from .refl _ _) Ioi_ae_eq_Ici.symm),
    Ioc_inter_Ioi,max_eq_right (show 0 ≤ (z.1:ℝ) from z.1.val_nonneg),setIntegral_const,smul_eq_mul]
  by_cases hz : z.1 ∈ Ioc 0 T
  · rw [Real.volume_real_Ioc_of_le (NNReal.coe_le_coe.mpr hz.2)]
    simp only [G,activeValue,onTime,block,indicator_of_mem hz,ramp,mul_assoc]
  · simp [G,activeValue,onTime,block,hz]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

def finiteNoise (N : Ω → Measure Point) (ν : Measure Point) (b : Ω → Point → ℝ)
    (g : Test) (ω : Ω) := finiteRead (N ω) (b ω) g - finiteRead ν (b ω) g

def finiteTrace (N : Ω → Measure Point) (ν : Measure Point) (b : Ω → Point → ℝ)
    (f : ℝ →ᵇ ℝ) (ω : Ω) (t : ℝ) :=
  finiteAt (N ω) (b ω) f t - finiteAt ν (b ω) f t

def FiniteOn (P : Measure Ω) (N : Ω → Measure Point) (ν : Measure Point)
    (b : Ω → Point → ℝ) (f : ℝ →ᵇ ℝ) :=
  SFinite ν ∧ ∀ᵐ ω ∂P, SFinite (N ω) ∧ ∀ T, Integrable (activeValue (b ω) f T) (N ω) ∧
    Integrable (activeValue (b ω) f T) ν

theorem finite_ramps {N : Ω → Measure Point} {ν : Measure Point} {b : Ω → Point → ℝ}
    {f : ℝ →ᵇ ℝ} (h : FiniteOn P N ν b f) :
    TimeIBP P (finiteTrace N ν b f) (ramps (finiteNoise N ν b) f) := by
  let := h.1
  constructor
  · filter_upwards [h.2] with ω hw n
    let := hw.1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)]
    simpa using! (finite_fubini (N ω) (b ω) f n (hw.2 n).1).1.sub
      (finite_fubini ν (b ω) f n (hw.2 n).2).1
  · intro q hq
    filter_upwards [h.2] with ω hw
    let := hw.1
    obtain ⟨hi,he⟩ := finite_fubini (N ω) (b ω) f (Real.toNNReal q) (hw.2 _).1
    obtain ⟨hj,hf⟩ := finite_fubini ν (b ω) f (Real.toNNReal q) (hw.2 _).2
    have h' := (integral_sub hi hj).trans (congrArg₂ HSub.hSub he hf)
    rw [intervalIntegral.integral_of_le hq.le]
    simpa only [Real.coe_toNNReal _ hq.le] using! h'
end SHEClosed.Actual
