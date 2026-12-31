import G19DualRead
import TriHeatBudget
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual SHEClosed.Actual.Limit
open SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported Unified.Conv
noncomputable section
namespace SHEUnified.Group19.Triangle
set_option maxHeartbeats 600000

open SHEClosed.Actual.PathSpace SHEUnified.TriHeat Unified.Local16
open Group02.RegDensity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {b : ClockRoot.Driver P F a} {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}
    {q : ℝ}

theorem dual_strip (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hp : 0 ≤ q) (hq : q ≤ (T:ℝ))
    (hr : represents P read (path v) v) (hm : StripEq P T ν v N) :
    ∀ᵐ w ∂P, (∫ s in (0:ℝ)..q, driftResidual (pairing read f.toBoundedContinuousFunction)
      (pairing read (SHEClosed.Actual.second f hf)) (path v w) s) =
      q * (∫ y, f y ∂ν) + inner ℝ (dualTest f hf q) (N T w) := by
  filter_upwards [hr,hm] with w hw hw'
  have hE := Measure.ae_ae_of_ae_prod (ae_mono (sub_strip hq) hw')
  have hR := ae_mono (Measure.restrict_mono (show Ioc (0:ℝ) q ⊆ Ioi 0 from fun _ hz => hz.1) le_rfl) hw
  refine (dual_read f hf q (path v w) (ClockRoot.U T ν N w) hp ?_).trans ?_
  · filter_upwards [hE,hR] with s hs hs'
    filter_upwards [hs,hs'] with x hx hx'
    rw [hx']
    exact hx
  unfold ClockRoot.U
  rw [inner_add_right,dual_init f hf q ν T hp (by simpa using hq)]

theorem dual_stage (hu : Paths.PredictableField F.predictable u)
    (hk : 0 < k) (st : TriHeat.Stage b h k ν u v)
    (hm : MildAt b h k T ν u v N)
    (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hp : 0 ≤ q) (hq : q ≤ (T:ℝ)) :
    ∀ᵐ w ∂P, (∫ s in (0:ℝ)..q, driftResidual (pairing read f.toBoundedContinuousFunction)
      (pairing read (SHEClosed.Actual.second f hf)) (path v w) s) =
      q * (∫ y, f y ∂ν) + inner ℝ (dualTest f hf q) (N T w) :=
  dual_strip f hf hp hq (st.represented hu hk) hm.mild

theorem dual_residual {V : ℕ → Paths.Field Ω} {j : ℕ → ℕ}
    {J : ℕ → (ℝ →ᵇ ℝ) → ℚ → Ω → ℝ}
    (hu : Paths.PredictableField F.predictable u) (app : TriHeat.Approx b h ν u V)
    (proj : ∀ (i : ℕ) (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
      (q : ℚ), 0 < (q:ℝ) → ∀ (T : ℕ), (q:ℝ) ≤ (T:ℝ) → ∀ N,
      MildAt b h (j i + 1) T ν u (V (j i)) N →
      ∀ᵐ w ∂P, inner ℝ (dualTest f hf q) (N T w) = J i f.toBoundedContinuousFunction q w) :
    RationalResidual P ν (fun i => path (V (j i))) J := by
  intro f hf q hp i
  obtain ⟨T,hT⟩ := exists_nat_ge (q:ℝ)
  obtain ⟨M,hm⟩ := (app (j i)).solves T
  filter_upwards [dual_stage hu (Nat.succ_pos _) (app (j i)) hm f hf hp.le hT,
    proj i f hf q hp T hT M hm] with w hw hw'
  exact hw.trans (congrArg (_ + ·) hw')

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.dual_strip
#print axioms SHEUnified.Group19.Triangle.dual_strip
#check @SHEUnified.Group19.Triangle.dual_stage
#print axioms SHEUnified.Group19.Triangle.dual_stage
#check @SHEUnified.Group19.Triangle.dual_residual
#print axioms SHEUnified.Group19.Triangle.dual_residual

