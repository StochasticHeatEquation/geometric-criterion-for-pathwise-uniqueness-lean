import DotRegularization
import DotDensityRead

/-! Full-time test processes used for recovery. A variant of the
fixed-projection calculation that changes the coefficient at every n. -/
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.PathSpace.DotFinite
open SHEClosed.Actual.PathSpace.Group08 Group17.StableArray
open SHEClosed.Actual.Limit DotIntegrals.Recorded G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
variable {m T : ℕ} {r : Parameters}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F₀ : Filtration ℝ≥0 mΩ}
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)}
open Unified.Mild
open SHEClosed.Conditional (pairing averaged_identity RampLaws)
open SHEClosed.Actual (realRead L1Read LocalField Averaged Tests second flat flat_good
  realized_tests realized_white stable_limit_ramps gaussian_recovery stable_recovery
  rampAt ramp_agrees ramp_good horizon_ibp residual_int residual_cont)
open scoped BoundedContinuousFunction CompactlySupported

abbrev Noise (Ω : Type*) := ℝ≥0 → Test → Ω → ℝ
abbrev ErrorRate := ℝ → ℝ≥0∞ → ℝ≥0∞
def Small (d : ErrorRate) := ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η →
  ∃ l : ℝ≥0∞, 0 < l ∧ l ≤ 1 ∧ d ε l ≤ η

def weightTest (g : Test) (z : Plane) := g (z.1.toNNReal,z.2)
def onClass (r : Parameters) (T : ℕ) (i : Fin m) (g : Test)
    (x : Extended slabs m r.p) (z : Plane) :=
  weightTest g z * project r T i x z

def onSource (r : Parameters) (s : Scheme r.a) (v : Paths.Field Ω)
    (g : Test) (ω : Ω) (z : Plane) :=
  weightTest g z * coeffField r s v ω z

theorem weightTest_meas {g : Test} (hg : Good g) : Measurable (weightTest g) :=
  hg.1.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

theorem class_read (r : Parameters) (T : ℕ) (i : Fin m) {g : Test} (hg : Good g) :
    Read r.a (T+1) (onClass r T i g) := by
  obtain ⟨M,hM⟩ := hg.2
  letI : Fact (1 ≤ ENNReal.ofReal r.a) := ⟨ENNReal.one_le_ofReal.mpr r.ok.lower.le⟩
  exact read_lp r.ok.lower.le (project_cont r T i) (weightTest_meas hg)
    (M:=M) (fun _ => hM _)

variable {X : Ω → Observed slabs m} {v : Fin m → Paths.Field Ω}
    {H : Noise Ω} {ρ : ErrorRate} {i : Fin m}

theorem source_rep (h : Realized P F₀ X v) (r : Parameters) (s : Scheme r.a)
    (T : ℕ) (i : Fin m) (g : Test) :
    ∀ᵐ ω ∂P, onClass r T i g (r.append s (X ω)) =ᵐ[Clock.spaceTime (↑(T+1 : ℕ))]
      onSource r s (v i) g ω := by
  filter_upwards [(h.source r s T i).represents] with ω hw
  filter_upwards [hw] with z hz using congrArg (weightTest g z * ·) hz

/-- Estimates on the actual full-time processes, including the paths and
integration by parts at each horizon. -/
structure Tested (r : Parameters) (s : Scheme r.a) (ρ : ErrorRate) (P : Measure Ω)
    (X : Ω → Observed slabs m) (i : Fin m) (H : Noise Ω) : Prop where
  tests : Tests P H
  meas : ∀ T : ℕ, ∀ g, Good g → Measurable (H (↑(T+1 : ℕ)) g)
  error : ∀ T : ℕ, ∀ g, Good g → ∀ ε : ℝ, 0 < ε → ∀ η d : ℝ≥0∞,
    d ≤ 1 → ρ ε d ≤ η → Risk P r.a (T+1) gridIndex (fun ω => r.append s (X ω))
      (packed r) (onClass r T i g) (H (↑(T+1 : ℕ)) g) ε η d

open Stable
variable [IsProbabilityMeasure P] [F₀.IsComplete P] [F₀.IsRightContinuous] {γ : ℝ}

theorem tested_white (ok : RootAux.Admissible 2 γ) (s : Scheme 2)
    (h : Realized P F₀ X v) {W : WhiteNoise P F₀}
    (ha : (fun ω => (X ω).2) =ᵐ[P] packWhite ∘ whiteSheet W)
    (w : Gaussian.Multiplier W 1 (amplitude s γ (v i))) :
    Tested (config ok) s whiteModulus P X i w.noise := by
  refine ⟨SHEClosed.Actual.white_tests w,
    fun _ g hg => (w.noise_adapted hg _).mono (F₀.le _) le_rfl,?_⟩
  intro T g hg ε he η d hd hb
  let U := onSource (config ok) s (v i) g
  have hf : Gaussian.integrand 1 (amplitude s γ (v i)) g = sample U := by
    funext t ω y
    simp [U,onSource,weightTest,coeffField,sample,Gaussian.integrand,ClockRoot.realField,config]
  have hp : PredictableField F₀ (sample U) := hf ▸ Gaussian.predictable_integrand w.predictable 1 hg.1
  have hl : LocallySquareIntegrable P (sample U) := hf ▸ w.testLocal hg
  have hy : w.noise (↑(T+1 : ℕ)) g = fun ω =>
      Real.sqrt 2 * localIntegral W hp hl (↑(T+1 : ℕ)) ω := by
    funext ω
    simp only [Gaussian.Multiplier.noise,dite_eq_left hg]
    congr 2
  exact white_error (D:=packed (m:=m) (config ok))
    (X:=fun ω => (config ok).append s (X ω)) (white_record_of_ae W ha)
    (source_rep h (config ok) s T i g)
    (fun ω => (weightTest_meas hg).mul ((h.source (config ok) s T i).measurable ω))
    hp hl (EventuallyEq.of_eq hy) he hd hb

def jumpMod (α : Stable.Index) (ε : ℝ) (d : ℝ≥0∞) :=
  modulus ε (BridgeScale.C α * d^α.val + d)

theorem jump_small (α : Stable.Index) : Small (jumpMod α) := by
  intro ε he η hη
  obtain ⟨d,hd,hm⟩ := modulus_small (zero_lt_one.trans α.property.1)
    (BridgeScale.C_lt_top α).ne he hη
  refine ⟨min d 1,lt_min hd zero_lt_one,min_le_right ..,le_trans ?_ hm⟩
  have hb : BridgeScale.C α * (min d 1)^α.val + min d 1 ≤ BridgeScale.C α * d^α.val + d :=
    add_le_add (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (min_le_left ..)
      (zero_lt_one.trans α.property.1).le)) (min_le_left ..)
  unfold jumpMod modulus
  gcongr

def MarkedSignal {α : Stable.Index} (J : MarkedPRM α P F₀)
    (s : Scheme α.val) (γ : ℝ) (u : Paths.Field Ω) (H : Noise Ω) :=
  ∀ g, Good g → Compensated J (timeMarkField 1 (amplitude s γ u) g) (fun t => H t g) ∧
    Adapted F₀ (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω

theorem tested_jump {α : Stable.Index} (ok : RootAux.Admissible α.val γ) (s : Scheme α.val)
    (h : Realized P F₀ X v) (hl : LocalField P (v i)) {J : MarkedPRM α P F₀}
    (ha : (fun ω => (X ω).2) =ᵐ[P] pack ∘ fullArray J .all)
    (hi : MarkedSignal J s γ (v i) H) :
    Tested (config ok) s (jumpMod α) P X i H := by
  refine ⟨realized_tests ok.power ok.sub (h.pred i) hl (b:=s) (Or.inr ⟨α,J,rfl,hi⟩),
    fun _ g hg => ((hi g hg).2.1 _).mono (F₀.le _) le_rfl,?_⟩
  intro T g hg ε he η d _ hb
  let U := onSource (config ok) s (v i) g
  have hI : Compensated J (lift positive U) (fun t => H t g) := by
    convert (hi g hg).1 using 1
    funext z
    simp [lift,positive,U,onSource,weightTest,coeffField,ClockRoot.realField,timeMarkField,config]
  have hp : PredictableField F₀ (sample U) := by
    have hf : Gaussian.integrand 1 (amplitude s γ (v i)) g = sample U := by
      funext t ω y
      simp [U,onSource,weightTest,coeffField,sample,Gaussian.integrand,ClockRoot.realField,config]
    rw [← hf]
    exact Gaussian.predictable_integrand (amplitude_pred s γ (h.pred i)) 1 hg.1
  exact jump_error (D:=packed (m:=m) (config ok))
    (X:=fun ω => (config ok).append s (X ω)) (jump_record_of_ae J ha)
    (source_rep h (config ok) s T i g)
    (fun ω => (weightTest_meas hg).mul ((h.source (config ok) s T i).measurable ω))
    hp hI EventuallyEq.rfl he hb

end DotIntegrals.Regularization
end
