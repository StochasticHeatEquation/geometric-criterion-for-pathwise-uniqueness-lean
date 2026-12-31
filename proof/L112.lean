import T12
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
namespace Physical
variable {Ω : Type} [MeasurableSpace Ω]

theorem bounded_product {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Measurable g)
    (M : ℝ) (h : ∀ x, |g x| ≤ M) : Integrable (fun x => f x*g x) μ := by
  refine (hf.abs.mul_const M).mono' (hf.aestronglyMeasurable.mul
    hg.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)

variable (D : PathData Ω) {a : ℝ} (ha : 0 < a) (A : Suite)
    (ρ : ℝ × Ω → ℝ → ℝ)
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (R b : ℝ)
local notation "vol₁₂" => boxVol μ D.T R a b

def ca (a σ : ℝ) (φ dh : Test) (p : Point Ω) :=
  lift φ p + atH a p * lift dh p + σ * lift φ p
def cb (a : ℝ) (ds : Test) (p : Point Ω) := -atH a p * lift ds p
def cc (a : ℝ) (dxx : Test) (p : Point Ω) := -atH a p / 2 * lift dxx p
theorem left_integrable [IsSFiniteKernel D.m] (i : ℕ) (σ : ℝ) (φ dh ds dxx : Test)
    (ia : Integrable (ca a σ φ dh) vol₁₂) (ib : Integrable (cb a ds) vol₁₂)
    (ic : Integrable (cc a dxx) vol₁₂) :
    Integrable (hu P D ha A i σ φ dh) vol₁₂ ∧
    Integrable (tu P D ha A i ds) vol₁₂ ∧ Integrable (xu P D ha A i dxx) vol₁₂ := by
  let W := win P D ha
  have hs : Measurable W.s := measurable_fst.comp measurable_fst
  have hh : Measurable (atH a : Point Ω → ℝ) :=
    (posH_meas a).comp (measurable_snd.comp measurable_snd)
  obtain ⟨rn,rs⟩ := P.path_readable D (fun p : Point Ω => p.1.2) (fun p => p.1.1)
    (atH a) (fun p => p.2.1) (fun _ => posH_pos ha _) (by fun_prop) hs hh (by fun_prop)
  have he : MeasurableSet (W.active i) := measurableSet_lt hs (rs i).1
  obtain ⟨mp,_,mf⟩ := P.tests_meas A W.now rn
  have mt := (P.tests_meas A (W.stopped i) (rs i).2).2.1
  obtain ⟨M,_,bd⟩ := P.bounded A
  exact ⟨bounded_product (ia.indicator he) mp M
      (fun p => (bd _ (W.now p).nz _ (W.now p).prob).1),
    bounded_product ib mt M
      (fun p => (bd _ (W.stopped i p).nz _ (W.stopped i p).prob).2.1),
    bounded_product (ic.indicator he) mf M
      (fun p => (bd _ (W.now p).nz _ (W.now p).prob).2.2.1)⟩

theorem gate_product {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (E : Set X) (f g : X → ℝ) (K : ℝ) (kf : 0 ≤ K) (hf : ∀ᵐ x ∂μ, |f x| ≤ K)
    (B : X → ℝ) (hb : Integrable B μ)
    (bg : ∀ᵐ x ∂μ, x ∈ E → |g x| ≤ B x)
    (me : AEStronglyMeasurable (fun x => E.indicator f x * g x) μ) :
    Integrable (fun x => E.indicator f x * g x) μ := by
  refine (hb.abs.const_mul K).mono' me ?_
  filter_upwards [hf,bg] with x h k
  rw [Real.norm_eq_abs,abs_mul]
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx]
    exact mul_le_mul h ((k hx).trans (le_abs_self _)) (abs_nonneg _) kf
  rw [indicator_of_notMem hx,abs_zero,zero_mul]
  exact mul_nonneg kf (abs_nonneg _)

-- No expectation is imposed outside the active set.
theorem right_integrable (i : ℕ) (σ : ℝ) (φ : Test)
    (K : ℝ) (hk : 0 ≤ K) (hf : ∀ᵐ p ∂vol₁₂, |lift φ p| ≤ K)
    (B : ℝ × Ω → ℝ) (hb : Integrable B (ST μ D.T))
    (bd : ∀ᵐ p ∂vol₁₂, p ∈ (win P D ha).active i →
      |-atH a p * hPsi P D ha A ρ p + σ * valPsi P D ha A p| ≤ B p.1 ∧
      |atH a p * generator P D ha A ρ p| ≤ B p.1 ∧
      |-atH a p/2 * xxH P D ha A ρ p| ≤ B p.1)
    (ma : AEStronglyMeasurable (hv P D ha A ρ i σ φ) vol₁₂)
    (mb : AEStronglyMeasurable (tv P D ha A ρ i φ) vol₁₂)
    (mc : AEStronglyMeasurable (xv P D ha A ρ i φ) vol₁₂) :
    Integrable (hv P D ha A ρ i σ φ) vol₁₂ ∧
    Integrable (tv P D ha A ρ i φ) vol₁₂ ∧ Integrable (xv P D ha A ρ i φ) vol₁₂ := by
  have ih : Integrable (fun p : Point Ω => B p.1) vol₁₂ :=
    hb.comp_fst ((space R).prod (cut a b))
  exact ⟨gate_product ((win P D ha).active i) (lift φ)
      (fun p => -atH a p * hPsi P D ha A ρ p + σ * valPsi P D ha A p)
      K hk hf _ ih (bd.mono (fun _ h e => (h e).1)) ma,
    gate_product ((win P D ha).active i) (lift φ)
      (fun p => atH a p * generator P D ha A ρ p)
      K hk hf _ ih (bd.mono (fun _ h e => (h e).2.1)) mb,
    gate_product ((win P D ha).active i) (lift φ)
      (fun p => -atH a p/2 * xxH P D ha A ρ p)
      K hk hf _ ih (bd.mono (fun _ h e => (h e).2.2)) mc⟩
#print axioms left_integrable
#print axioms right_integrable
end Physical
end Gen.Par
