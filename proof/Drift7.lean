import Regular7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

variable (s j w b₀ f : Polynomial ℝ) (hj : j.eval 0 = 0)
local notation "A₇" => suiteOf s j w b₀ f hj
theorem drift_from_stopped {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : X → State) (r : ℕ → X → State) (active : ℕ → Set X) (σ : ℝ)
    (h x φ dh ds dxx : X → ℝ) (ρ : X → ℝ → ℝ)
    (sign : P.ShapeSign A₇ σ)
    (pos : ∀ u, 0 ≤ φ u)
    (ha : Integrable (fun u => φ u + h u*dh u + σ*φ u) μ)
    (hb : Integrable (fun u => -h u*ds u) μ)
    (hc : Integrable (fun u => -h u/2*dxx u) μ)
    (stop : ∀ᵐ u ∂μ, (∀ᶠ i in atTop, u ∈ active i ∧ r i u = q u) ∨
      ((q u).z = 0 ∧ Tendsto (fun i => (r i u).z) atTop (𝓝 0)))
    (good : ∀ᵐ u ∂μ, (q u).z = 0 ∨ (0 < h u ∧ Measurable (ρ u) ∧
      (∀ y, 0 ≤ ρ u y) ∧ Integrable (ρ u) ∧ Integrable (fun y => ρ u y ^ 2) ∧
      (q u).z = P.q1 (ρ u) (x u) (h u) ∧ (q u).n = P.law (h u) (x u) (ρ u)))
    (meas : ∀ i, AEStronglyMeasurable (fun u => P.weak A₇ (q u) (r i u)
      ((active i).indicator (fun y => φ y+h y*dh y+σ*φ y) u) (-h u*ds u)
      ((active i).indicator (fun y => -h y/2*dxx y) u)) μ)
    (ibp : ∀ i, (∫ u, P.weak A₇ (q u) (r i u)
      ((active i).indicator (fun y => φ y+h y*dh y+σ*φ y) u) (-h u*ds u)
      ((active i).indicator (fun y => -h y/2*dxx y) u) ∂μ) =
      ∫ u, (active i).indicator φ u *
        (if (q u).z = 0 then 0 else P.pointDrift A₇ σ (ρ u) (x u) (h u)) ∂μ) :
    (∫ u, P.adjoint A₇ σ (h u) (φ u) (dh u) (ds u) (dxx u) (q u) ∂μ) ≤ 0 := by
  refine P.removeStops A₇ μ q r active _ _ _ ha hb hc stop meas ?_
  intro i
  rw [ibp i]
  apply integral_nonpos_of_ae
  filter_upwards [good] with u hu
  apply mul_nonpos_of_nonneg_of_nonpos (indicator_nonneg (fun y _ => pos y) u)
  split
  · exact le_rfl
  next hn =>
    obtain ⟨hh,hr,hp,hi,hi2,he,_⟩ := hu.resolve_left hn
    exact P.regular_sign s j w b₀ f hj σ sign hh hr hp hi hi2
      (he ▸ lt_of_le_of_ne (q u).nz (Ne.symm hn))
#print axioms drift_from_stopped
end Gen.Par
