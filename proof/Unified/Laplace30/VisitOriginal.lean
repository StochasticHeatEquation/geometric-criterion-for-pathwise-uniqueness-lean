import Unified.Laplace30.FirstFloor

/-!
V8 modified-first-visit-increment-proof, cf. 42166d6c.
Statement 0613e3780fb676058ad2fb0b8b9d00bb37833757be82aba66266ceae4eda6c9c
Proof cc4be16033864107752e4a59c98cd42539537c4903d0c848cb459b69b8a8f93a

Conditional only on two projections of the original preceding lemmas.
The test in the conclusion is the open ball plus the heat kernel. The
regularization, ordinary solution law and start are quantified after
the constants. The unit-time lower bound follows from the heat mean.
-/

open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse.FirstVisit

universe u
set_option maxHeartbeats 150000
variable {α γ H C₂ : ℝ}

/-- The second display of coarse-test, including the extension to η > 1.
It is enough to apply this assertion to the open unit interval. -/
def CoarseUpper (α γ : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
    ∀ K : Terminal, SchemeTerminal.{u} r γ T K →
    ∀ π₀ : State, IsProbabilityMeasure π₀.toMeasure →
    Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
    ∀ J : Set ℝ, OrdConnected J → J ⊆ Icc (-2:ℝ) 2 → 0 < volume.real J →
    ∀ η A : ℝ, 0 < η → 1 ≤ A →
    value K (windowTest J η) (A.toNNReal • π₀) ≤
      C * exp (-(d*A^(1-γ))) + exp (-(d*A*volume.real J/η))

/-- First conclusion of laplace-order on the original test class. -/
def LaplaceOrder (α γ : ℝ) : Prop :=
  ∀ (r : Regularization α) (T : ℝ≥0), 0 < T →
    ∀ K : Terminal, SchemeTerminal.{u} r γ T K →
    ∀ (f : ℝ → ℝ) (L : ℝ), Test f L → Tendsto f (cocompact ℝ) (𝓝 0) →
    {x | ¬ ContinuousAt f x}.Finite →
    StartConvex (value K f) ∧ Multiplies (value K f)

theorem convex_at_one (order : LaplaceOrder.{u} α γ) (r : Regularization α)
    (K : Terminal) (hs : SchemeTerminal.{u} r γ 1 K)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) : StartConvex (value K f) := by
  refine (all_borel_order hs.prob (hs.mean zero_lt_one) ?_ hf).1
  intro g B hg cg kg
  refine order r 1 zero_lt_one K hs g B hg ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(show IsCompact (tsupport g) from kg).compl_mem_cocompact] with x hx
    exact (image_eq_zero_of_notMem_tsupport (show x ∉ tsupport g from hx)).symm
  · exact finite_empty.subset fun x h => False.elim (h cg.continuousAt)

theorem zero_mass (K : Terminal) (f : ℝ → ℝ) (μ ν : State)
    (h : mass ν = 0) : delta K f μ ν = 0 := by
  rw [mass_eq] at h
  have hv : ν = 0 := (FiniteMeasure.mass_zero_iff ν).mp (NNReal.coe_eq_zero.mp h)
  simp [delta,hv]

/-- No mesh or bridge hypothesis. All regularizations and all ε in [0,1]
work, since the coarse upper estimate has no exhaustion restriction. -/
theorem all_regularizations (_ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (_hC₂ : 0 ≤ C₂)
    (coarse : CoarseUpper.{u} α γ) (order : LaplaceOrder.{u} α γ) :
    ∃ b : ℝ, 0 < b ∧
      ∀ r : Regularization α, ∀ K : Terminal, SchemeTerminal.{u} r γ 1 K →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 1 → b * mass ν ≤ delta K (modified H ε) μ ν := by
  obtain ⟨d,C,hd,_,upper⟩ := coarse 1 zero_le_one
  let L := exp (-(windowFactor H * (2*C₂)))
  obtain ⟨b,hb,gap⟩ := difference_from_two_sides (C := C) hg.2
    (show 0 < L from exp_pos _) hd
  refine ⟨b,hb,?_⟩
  intro r K hs μ ν hμ hν hz ε he
  rcases (mass_nonneg ν).eq_or_lt with heq | hp
  · rw [zero_mass K (modified H ε) μ ν heq.symm,←heq,mul_zero]
  have hH' : 0 < H := lt_of_lt_of_le (by norm_num) hH
  have hf := modified_test hH' he.1
  have cv := convex_at_one order r K hs hf
  have dec := cv.decreases (value_nn _ _) (fun η => by
    let := hs.prob η
    exact hf.value_le K η)
  obtain ⟨π₀,hprob,hint,hmom,heq⟩ := normalized_increment hν hp
  have hj : Metric.ball (0:ℝ) 1 ⊆ Icc (-2:ℝ) 2 := by
    intro x hx
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have ho : OrdConnected (Metric.ball (0:ℝ) 1) := by
    rw [Real.ball_eq_Ioo]
    infer_instance
  have hlen : 1 ≤ volume.real (Metric.ball (0:ℝ) 1) := by
    rw [Real.volume_real_ball zero_le_one]
    norm_num
  have hl : L ≤ value K (modified H ε) μ :=
    modified_floor hH' he (hs.prob μ) (hs.mean zero_lt_one) hμ
  have h := gap _ cv dec μ π₀ _ 1 (mass ν) zero_lt_one hlen ⟨hp.le,hz⟩ hl
    (fun A hA => (modified_upper hH' he.1 (hs.prob _)).trans
      (upper r 1 le_rfl (by norm_num) K hs π₀ hprob hint hmom _ ho hj
        (zero_lt_one.trans_le hlen) 1 A zero_lt_one hA))
  rw [heq] at h
  exact h

/-- Literal quantifier order and test, with the original Δ expanded. -/
theorem modified_first_visit_increment_of_originals
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₂ : 0 ≤ C₂)
    (coarse : CoarseUpper.{u} α γ) (order : LaplaceOrder.{u} α γ) :
    ∃ ε₀ c ξ R : ℝ, 0 < ε₀ ∧ 0 < c ∧ 0 < ξ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ → Icc (-R) R ⊆ r.D →
      ∀ K : Terminal, SchemeTerminal.{u} r γ 1 K →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 ε₀ →
      ∀ f : ℝ → ℝ, f = (fun x => (Metric.ball (0:ℝ) 1).indicator
        (fun _ => (1:ℝ)) x + ε * heatKernel H x) →
      c * mass ν ≤ value K f μ - value K f (μ + ν) := by
  obtain ⟨b,hb,h⟩ := all_regularizations ha hg hH hC₂ coarse order
  refine ⟨1,b,1,1,zero_lt_one,hb,zero_lt_one,zero_lt_one,?_⟩
  intro r _ _ K hs μ ν hμ hν hz ε he f hf
  have eq : f = modified H ε := by
    rw [hf]
    funext x
    simp only [modified,windowOne,windowTest,div_one]
  rw [eq]
  exact h r K hs μ ν hμ hν hz ε he

end Unified.Laplace30.Coarse.FirstVisit
