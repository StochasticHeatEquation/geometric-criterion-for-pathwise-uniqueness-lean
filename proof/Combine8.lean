import Expectation8
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

variable {X : Type*} [MeasurableSpace X]
-- The three identities keep the stopped test only in the physical-time summand.
theorem combine_three (μ : Measure X) (D : Set X) (φ h σ : X → ℝ)
    (a b c ψ F H dh L dxx : X → ℝ)
    (i : Integrable (fun u => D.indicator a u * ψ u) μ)
    (j : Integrable (fun u => b u * F u) μ)
    (k : Integrable (fun u => D.indicator c u * H u) μ)
    (p : Integrable (fun u => D.indicator φ u * (-h u*dh u+σ u*ψ u)) μ)
    (q : Integrable (fun u => D.indicator φ u * (h u*L u)) μ)
    (r : Integrable (fun u => D.indicator φ u * (-h u/2*dxx u)) μ)
    (scale : (∫ u, D.indicator a u * ψ u ∂μ) =
      ∫ u, D.indicator φ u * (-h u*dh u+σ u*ψ u) ∂μ)
    (time : (∫ u, b u * F u ∂μ) = ∫ u, D.indicator φ u * (h u*L u) ∂μ)
    (space : (∫ u, D.indicator c u * H u ∂μ) = ∫ u, D.indicator φ u * (-h u/2*dxx u) ∂μ) :
    (∫ u, D.indicator a u * ψ u + b u * F u + D.indicator c u * H u ∂μ) =
      ∫ u, D.indicator φ u * (-h u*dh u+σ u*ψ u+h u*L u-h u/2*dxx u) ∂μ := by
  have ij : Integrable (fun u => D.indicator a u * ψ u + b u * F u) μ := i.add j
  rw [integral_add ij k,integral_add i j,scale,time,space,← integral_add' p q,
    ← integral_add' (p.add q) r]
  apply integral_congr_ae
  filter_upwards with u
  simp only [Pi.add_apply]
  ring

variable (s j w b₀ f : Polynomial ℝ) (hj : j.eval 0 = 0)
local notation "A₈" => suiteOf s j w b₀ f hj
theorem window_drift (μ : Measure X) (W : Window X) (σ : ℝ)
    (φ dh ds dxx : X → ℝ) (ρ : X → ℝ → ℝ)
    (sign : P.ShapeSign A₈ σ) (pos : ∀ u, 0 ≤ φ u)
    (ha : Integrable (fun u => φ u + W.h u*dh u + σ*φ u) μ)
    (hb : Integrable (fun u => -W.h u*ds u) μ)
    (hc : Integrable (fun u => -W.h u/2*dxx u) μ)
    (ma : Measurable (fun u => φ u + W.h u*dh u + σ*φ u))
    (mb : Measurable (fun u => -W.h u*ds u))
    (mc : Measurable (fun u => -W.h u/2*dxx u))
    (ms : Measurable W.s) (mt : ∀ i, Measurable (W.τ i))
    (mq : Readable W.now) (mr : ∀ i, Readable (W.stopped i))
    (endcase : ∀ᵐ u ∂μ, W.Ending u)
    (good : ∀ᵐ u ∂μ, ∃ hh : 0 < W.h u,
      W.now u = P.stateAt (ac (ρ u)) (W.h u) (W.x u) hh ∧ Measurable (ρ u) ∧
      (∀ y, 0 ≤ ρ u y) ∧ Integrable (ρ u) ∧ Integrable (fun y => ρ u y ^ 2))
    (ibp : ∀ i, (∫ u, P.weak A₈ (W.now u) (W.stopped i u)
      ((W.active i).indicator (fun y => φ y+W.h y*dh y+σ*φ y) u) (-W.h u*ds u)
      ((W.active i).indicator (fun y => -W.h y/2*dxx y) u) ∂μ) =
      ∫ u, (W.active i).indicator φ u *
        (if (W.now u).z = 0 then 0 else P.pointDrift A₈ σ (ρ u) (W.x u) (W.h u)) ∂μ) :
    (∫ u, P.adjoint A₈ σ (W.h u) (φ u) (dh u) (ds u) (dxx u) (W.now u) ∂μ) ≤ 0 := by
  refine P.drift_from_stopped s j w b₀ f hj μ W.now W.stopped W.active σ W.h W.x
    φ dh ds dxx ρ sign pos ha hb hc ?_ ?_ ?_ ibp
  · exact endcase.mono (fun u hu => W.alternative u hu)
  · filter_upwards [good] with u hu
    obtain ⟨hh,he,hr,hp,hi,hi2⟩ := hu
    exact Window.regular_now W P u (ρ u) hh he hr hp hi hi2
  intro i
  exact (Window.readable_weak W P A₈ i mq (mr i) ms (mt i) ma mb mc).aestronglyMeasurable
#print axioms window_drift
end Gen.Par