import Heat10
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory

theorem state_bounds {a h L H x : ℝ} (hh : 0 < h) (hL : 0 < L) (hH : 0 < H)
    (m : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (cmp : ∀ y, L*witnessHeat a y ≤ P.weight h x y ∧ P.weight h x y ≤ H)
    (hz : 1/((m:ℝ)+1) ≤ ∫ y, witnessHeat a y ∂μ)
    (hm : (∫ _y : ℝ, (1:ℝ) ∂μ) ≤ (m:ℝ)+1) :
    (P.stateAt μ h x hh).z ∈ Icc (L/((m:ℝ)+1)) (H*((m:ℝ)+1)) := by
  have hw : Integrable (P.weight h x) μ :=
    (integrable_const H).mono' (P.aw h x).aestronglyMeasurable
      (Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs,abs_of_pos (P.wp hh x y)]
        exact (cmp y).2))
  have hu : Integrable (witnessHeat a) μ :=
    by
      by_contra hg
      exact ((show (0:ℝ)<1/((m:ℝ)+1) by positivity).trans_le hz).ne' (integral_undef hg)
  constructor
  · calc
      L/((m:ℝ)+1) = L*(1/((m:ℝ)+1)) := by ring
      _ ≤ L*∫ y, witnessHeat a y ∂μ := mul_le_mul_of_nonneg_left hz hL.le
      _ = ∫ y, L*witnessHeat a y ∂μ := (integral_const_mul L _).symm
      _ ≤ ∫ y, P.weight h x y ∂μ :=
        integral_mono (hu.const_mul L) hw (fun y => (cmp y).1)
  · calc
      (∫ y, P.weight h x y ∂μ) ≤ ∫ _y : ℝ, H*(1:ℝ) ∂μ :=
        integral_mono hw (integrable_const _) (fun y => by simpa using (cmp y).2)
      _ = H*(∫ _y : ℝ, (1:ℝ) ∂μ) := integral_const_mul H _
      _ ≤ H*((m:ℝ)+1) := mul_le_mul_of_nonneg_left hm hH.le

variable {Ω : Type*} [MeasurableSpace Ω]
theorem uniform_before {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (R : ℝ)
    (D : PathData Ω)
    (finite : ∀ o, ∀ s ∈ Icc 0 D.T, IsFiniteMeasure (D.m (s,o)))
    (z : ∀ o, ∀ s ∈ Icc 0 D.T, D.Z o s = ∫ y, witnessHeat a y ∂D.m (s,o))
    (mass : ∀ o, ∀ s ∈ Icc 0 D.T, D.mass o s = ∫ _y : ℝ, (1:ℝ) ∂D.m (s,o)) :
    ∃ L H : ℝ, 0 < L ∧ 0 < H ∧ ∀ m : ℕ, ∀ o : Ω, ∀ s : ℝ, 0 ≤ s →
      s < commonClock D.T (D.Z o) (D.mass o) (D.Aj o) (D.A₂ o) m →
      (D.Aj o s ≤ (m:ℝ)+1 ∧ D.A₂ o s ≤ (m:ℝ)+1) ∧
      ∀ h : ℝ, ∀ hh : h ∈ Icc a b, ∀ x : ℝ, |x| ≤ R →
        (P.stateAt (D.m (s,o)) h x (ha.trans_le hh.1)).z ∈
          Icc (L/((m:ℝ)+1)) (H*((m:ℝ)+1)) := by
  obtain ⟨L,H,hL,hH,cmp⟩ := P.heat_window ha hab R
  refine ⟨L,H,hL,hH,?_⟩
  intro m o s hs ht
  have hst : s ∈ Icc 0 D.T := ⟨hs,ht.le.trans (clock_bounds D.hT _ _ _ _ m).2⟩
  obtain ⟨hz,hm⟩ := pre_clock D.hT (D.Z o) (D.mass o) (D.Aj o) (D.A₂ o) m hs ht
  rw [z o s hst] at hz
  rw [mass o s hst,max_le_iff,max_le_iff] at hm
  letI := finite o s hst
  exact ⟨hm.2,fun h hh x hx =>
    P.state_bounds (ha.trans_le hh.1) hL hH m _ (cmp h hh x hx) hz hm.1⟩
#print axioms state_bounds
#print axioms uniform_before
end Gen.Par
