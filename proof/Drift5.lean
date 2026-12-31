import Generator5
import Insert5
import Weak5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (A : Suite)

theorem weakDrift {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : X → State) (r : ℕ → X → State) (active : ℕ → Set X)
    (a b c : X → ℝ) (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (stop : ∀ᵐ x ∂μ, (∀ᶠ i in atTop, x ∈ active i ∧ r i x = q x) ∨
      ((q x).z = 0 ∧ Tendsto (fun i => (r i x).z) atTop (𝓝 0)))
    (meas : ∀ i, AEStronglyMeasurable (fun x => P.weak A (q x) (r i x)
      ((active i).indicator a x) (b x) ((active i).indicator c x)) μ)
    (σ : ℝ) (φ density : X → ℝ) (M : X → Stats) (good : X → Prop)
    (pos : ∀ x, 0 ≤ φ x)
    (regular : ∀ᵐ x ∂μ, (q x).z = 0 ∨ good x)
    (sign : ∀ x, good x → ∀ v ∈ Ioc (0:ℝ) 1, P.shape A (M x) σ v ≤ 0)
    (generatorAt : ∀ᵐ x ∂μ, density x =
      (q x).z * P.Ω (q x).z * P.shape A (M x) σ (P.v (q x).z))
    (ibp : ∀ i, (∫ x, P.weak A (q x) (r i x)
      ((active i).indicator a x) (b x) ((active i).indicator c x) ∂μ) =
      (∫ x, (active i).indicator φ x * density x ∂μ)) :
    (∫ x, P.weak A (q x) (q x) (a x) (b x) (c x) ∂μ) ≤ 0 := by
  apply P.removeStops A μ q r active a b c ha hb hc stop meas
  intro i
  rw [ibp i]
  apply integral_nonpos_of_ae
  filter_upwards [regular,generatorAt] with x hx he
  rw [he]
  apply mul_nonpos_of_nonneg_of_nonpos (indicator_nonneg (fun y _ => pos y) x)
  rcases eq_or_lt_of_le (q x).nz with hz|hz
  · simp [← hz]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hz.le (P.om hz.le).1)
    (sign x (hx.resolve_left hz.ne') _ ⟨P.vp hz,(P.vr hz.le).2⟩)

def adjoint (σ h φ dh ds dxx : ℝ) (q : State) :=
  P.weak A q q (φ + h*dh + σ*φ) (-h*ds) (-h/2*dxx)
#print axioms weakDrift
end Gen.Par
