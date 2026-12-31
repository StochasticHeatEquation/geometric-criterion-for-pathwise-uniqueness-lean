import Compact10
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

theorem witness_positive {a : ℝ} (ha : 0 < a) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hne : μ ≠ 0) : 0 < ∫ y, witnessHeat a y ∂μ := by
  have hp (y : ℝ) : 0 < witnessHeat a y := by unfold witnessHeat φ; positivity
  have hm : Measurable (witnessHeat a) := by unfold witnessHeat;fun_prop
  have hi : Integrable (witnessHeat a) μ := by
    refine (integrable_const ((a/2:ℝ)^(-(1/2:ℝ))*φ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_pos (hp y)]
    unfold witnessHeat
    apply mul_le_of_le_one_right
    · unfold φ;positivity
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ha.le)
  have e : Function.support (witnessHeat a) = univ :=
    Set.eq_univ_of_forall (fun y => (hp y).ne')
  rw [integral_pos_iff_support_of_nonneg (fun y => (hp y).le) hi,e]
  exact Measure.measure_univ_pos.mpr hne

variable (s j w b₀ f : Polynomial ℝ) (hj : j.eval 0 = 0)
local notation "A₈" => suiteOf s j w b₀ f hj
theorem path_drift_live (μ : Measure X) (D : PathData Ω) [IsSFiniteKernel D.m]
    (sample : X → Ω) (t h x : X → ℝ) (hp : ∀ u, 0 < h u)
    (mo : Measurable sample) (mt : Measurable t) (mh : Measurable h) (mx : Measurable x)
    (σ : ℝ) (φ dh ds dxx : X → ℝ) (ρ : X → ℝ → ℝ)
    (sign : P.ShapeSign A₈ σ) (pos : ∀ u, 0 ≤ φ u)
    (ha : Integrable (fun u => φ u+h u*dh u+σ*φ u) μ)
    (hb : Integrable (fun u => -h u*ds u) μ)
    (hc : Integrable (fun u => -h u/2*dxx u) μ)
    (ma : Measurable (fun u => φ u+h u*dh u+σ*φ u))
    (mb : Measurable (fun u => -h u*ds u))
    (mc : Measurable (fun u => -h u/2*dxx u))
    (good : ∀ᵐ u ∂μ, D.m (t u,sample u) = ac (ρ u) ∧ Measurable (ρ u) ∧
      (∀ y, 0 ≤ ρ u y) ∧ Integrable (ρ u) ∧ Integrable (fun y => ρ u y ^ 2))
    (a : ℝ) (ha0 : 0 < a) (ch ct cx : Coord μ) (dhΨ L xxH : X → ℝ) :
    let W := P.windowFor D sample t h x hp
    let ψ := fun u => P.psi A₈ (W.now u).z (W.now u).n
    (∀ᵐ u ∂μ, t u < D.T ∧
      (∀ r ∈ Icc 0 D.T, IsFiniteMeasure (D.m (r,sample u))) ∧
      (∀ r ∈ Icc 0 D.T, W.Z u r = ∫ y, witnessHeat a y ∂D.m (r,sample u)) ∧
      (∀ r ∈ Ioc 0 D.T, ∃ l : ℝ, Tendsto (W.mass u) (𝓝[<] r) (𝓝 l)) ∧
      MonotoneOn (W.Aj u) (Icc 0 D.T) ∧ MonotoneOn (W.A₂ u) (Icc 0 D.T) ∧
      (∀ v ∈ Icc 0 D.T, D.m (v,sample u) ≠ 0 →
        (∀ r ∈ Icc 0 v, D.m (r,sample u) ≠ 0) ∧
        (∀ r ∈ Ioc 0 v, ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν ≠ 0 ∧
          Tendsto (W.Z u) (𝓝[<] r) (𝓝 (∫ y, witnessHeat a y ∂ν)))) ∧
      (∀ v ∈ Icc 0 D.T, ∃ l : ℝ, 0 ≤ l ∧ l ≤ (W.path u v).z ∧
        Tendsto (fun r => (W.path u r).z) (𝓝[<] v) (𝓝 l))) →
    (∀ᵐ u ∂μ, -h u*dhΨ u+σ*ψ u+h u*L u-h u/2*xxH u =
      if (W.now u).z = 0 then 0 else P.pointDrift A₈ σ (ρ u) (x u) (h u)) →
    (∀ i, Along ch
      (fun u => (W.active i).indicator (fun y => φ y+h y*dh y+σ*φ y) u * ψ u)
      (fun u => (W.active i).indicator φ u * (-h u*dhΨ u+σ*ψ u))) →
    (∀ i, Along ct
      (fun u => -h u*ds u * P.test A₈ (W.stopped i u).z (W.stopped i u).n)
      (fun u => (W.active i).indicator φ u * (h u*L u))) →
    (∀ i, Along cx
      (fun u => (W.active i).indicator (fun y => -h y/2*dxx y) u * P.H (A₈).F (W.now u).z)
      (fun u => (W.active i).indicator φ u * (-h u/2*xxH u))) →
    (∫ u, P.adjoint A₈ σ (h u) (φ u) (dh u) (ds u) (dxx u) (W.now u) ∂μ) ≤ 0 := by
  intro W ψ laws ident H T B
  refine P.path_drift s j w b₀ f hj μ D sample t h x hp mo mt mh mx σ φ dh ds dxx ρ
    sign pos ha hb hc ma mb mc good ch ct cx dhΨ L xxH ?_ ident H T B
  filter_upwards [laws] with u hu
  obtain ⟨ht,finite,hz,lm,ja,sq,alive,left⟩ := hu
  refine ⟨ht,?_,?_,left⟩
  · obtain ⟨K,hK⟩ := compact_upper (W.mass u) (D.rm (sample u)) lm
    have g : D.T ∈ Icc 0 D.T := ⟨D.hT,le_rfl⟩
    exact ⟨max K (max (W.Aj u D.T) (W.A₂ u D.T)),fun r hr =>
      max_le_max (hK r hr) (max_le_max (ja hr g hr.2) (sq hr g hr.2))⟩
  intro v hv p
  have hn : D.m (v,sample u) ≠ 0 := by
    intro h0
    change 0 < ∫ y, P.weight (h u) (x u) y ∂D.m (v,sample u) at p
    simp [h0] at p
  obtain ⟨now,prev⟩ := alive v hv hn
  refine compact_lower (W.Z u) ?_ (fun r hr => D.rz (sample u) r
    ⟨hr.1,hr.2.trans_le hv.2⟩) ?_
  · intro r hr
    have rT : r ∈ Icc 0 D.T := ⟨hr.1,hr.2.trans hv.2⟩
    letI := finite r rT
    rw [hz r rT]
    exact witness_positive ha0 _ (now r hr)
  · intro r hr
    obtain ⟨ν,hν,nν,e⟩ := prev r hr
    letI := hν
    exact ⟨_,witness_positive ha0 ν nν,e⟩
#print axioms witness_positive
#print axioms path_drift_live
end Gen.Par
