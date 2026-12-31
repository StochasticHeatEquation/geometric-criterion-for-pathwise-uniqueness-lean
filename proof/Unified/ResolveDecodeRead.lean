import Unified.ResolveDecodeMoment
import Unified.ResolveDecodeLimit

/-! A universal measurable time decoder. Its definition does not depend
on the sample space, the law of the initial measure, or the spatial test. -/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace Unified.Resolve
open Decode

def decode (t : ℝ) (R : ℕ → ℝ) := liminf (fun n => combine (poly t n) R) atTop

theorem measurable_decode (t : ℝ) : Measurable (decode t) :=
  Measurable.liminf (fun n => meas_combine (poly t n))

namespace Decode
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → State} {t : ℝ} {Y : ℝ × Ω → ℝ}

theorem decode_model (ht : 0 < t) (hx : Measurable ξ)
    (hy : Measurable Y) (hb : ∀ z, Y z ∈ Icc (0:ℝ) 1)
    (hc : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => Y (s,ω)) (Ici t) t)
    (R : ℕ → State → ℝ) (hm : ∀ n, Measurable (R n))
    (hr : ∀ n μ, R n μ ∈ Icc (0:ℝ) 1)
    (he : ∀ (n : ℕ) (A : Set State), MeasurableSet A →
      (∫ s in Ioi (0:ℝ), exp (-((n:ℝ)+1)*s) * (∫ ω in ξ ⁻¹' A, Y (s,ω) ∂P)) =
        ∫ ω in ξ ⁻¹' A, R n (ξ ω) ∂P) :
    (∀ᵐ ω ∂P, decode t (fun n => R n (ξ ω)) ∈ Icc (0:ℝ) 1) ∧
      ∀ A : Set State, MeasurableSet A →
        (∫ ω in ξ ⁻¹' A, Y (t,ω) ∂P) = ∫ ω in ξ ⁻¹' A, decode t (fun n => R n (ξ ω)) ∂P := by
  have hY (z : ℝ × Ω) : ‖Y z‖ ≤ 1 := (Real.norm_of_nonneg (hb z).1).trans_le (hb z).2
  have hs (ω : Ω) : Measurable (fun s => Y (s,ω)) := hy.comp (measurable_id.prodMk measurable_const)
  have hI (n : ℕ) : Integrable (fun ω => R n (ξ ω)) P :=
    Integrable.of_bound ((hm n).comp hx).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (Real.norm_of_nonneg (hr n _).1).trans_le (hr n _).2)
  refine readout hx (Y:=fun n ω => avg t (fun s => Y (s,ω)) n) (Z:=fun ω => Y (t,ω))
    (D:=fun n μ => combine (poly t n) (fun k => R k μ)) (b:=2) ?_
    (hy.comp (measurable_const.prodMk measurable_id))
    (fun n ω => avg_bound ht (hs ω) (fun _ => hY _) n) (fun _ => hb _) ?_
    (fun n => (meas_combine _).comp (measurable_pi_iff.mpr hm))
    (fun n => int_combine _ (R:=fun k ω => R k (ξ ω)) hI) ?_
  · intro n
    simp_rw [fun ω => avg_eq t (hs ω) (fun _ => hY _) n]
    exact (meas_combine _).comp (measurable_pi_iff.mpr (meas_moment hy))
  · filter_upwards [hc] with ω hw
    exact avg_tendsto ht (hs ω) (fun _ => hY _) hw
  intro n A hA
  let Q := P.restrict (ξ ⁻¹' A)
  have hi (k : ℕ) : Integrable (fun ω => moment (fun s => Y (s,ω)) k) Q :=
    (joint_int Q hy hY k).integral_prod_right
  simp_rw [fun ω => avg_eq t (hs ω) (fun _ => hY _) n]
  rw [combine_int _ (R:=fun k ω => moment (fun s => Y (s,ω)) k) hi,
    combine_int _ (R:=fun k ω => R k (ξ ω)) (fun k => (hI k).integrableOn)]
  refine congrArg (combine _) (funext fun k => ?_)
  exact (moment_eq Q hy hY k).trans (he k A hA)

end Decode
end Unified.Resolve
