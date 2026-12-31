import Unified.LinearInputs16.Drift
import Unified.Theory10.Killed
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C η : ℝ} {A : Heat}

/-- The only extra datum for a killed heat is that its zero-start
row is the usual measurable density at positive lags. For pathDensity
this identity is definitional. The estimates only use Heat.dom. -/
def killedRows {E : Type*} [MeasurableSpace E] (V : KilledDensity E)
    (f : Plane → ℝ → ℝ) (hf : Measurable (Function.uncurry f))
    (he : ∀ t x p, V.k t (0,x) p = if (0:ℝ) < p.1 ∧ p.1 < (t:ℝ)
        then f (p.1,x) p.2 else 0) : Rows V.heat where
  kernel p q := if q.1 < p.1 then f (p.1-q.1,p.2) q.2 else 0
  meas := by
    exact Measurable.ite (measurableSet_lt measurable_snd.fst measurable_fst.fst)
      (hf.comp (((measurable_fst.fst.sub measurable_snd.fst).prodMk measurable_fst.snd).prodMk
        measurable_snd.snd)) measurable_const
  read := by
    intro p hp
    have h0 : ⇑(V.heat.atom p.1.toNNReal 0 p.2) =ᵐ[volume] V.k p.1.toNNReal (0,p.2) :=
      (V.square p.1.toNNReal (0,p.2)).coeFn_toLp
    have h1 := reversed p h0
    rw [spaceTime_eq] at h1 ⊢
    filter_upwards [h1,ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with q h hq
    rw [backward,h,he]
    simp only [Real.coe_toNNReal _ hp.le,sub_lt_self _ hq.1,and_true,sub_pos]

end Unified.LinearInputs16

