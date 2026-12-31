import Unified.Laplace30.VisitMoment
import Unified.Laplace30.Marginal
import Unified.Laplace30.Pass34Laplace

/-!
V8 modified-first-visit-increment-proof, 42166d6c.
The two laws may be realized on different spaces. Uniqueness of the
ordinary marginals identifies each with the family constructed on one
fixed driver, to which the actual Laplace order applies.
-/
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open Unified.Local16 Unified.Local16.RootAux
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse.FirstVisit

universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
variable {α γ H C₂ : ℝ}

/-- The coefficient in both ordinary equations, in the notation of the
paper. The predictable field takes values in the nonnegative reals. -/
theorem ordinary_coefficient (r : Regularization α) (hg : 0 ≤ γ)
    {Ω : Type u} (v : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    (SHEClosed.Actual.amplitude r.scheme γ v t ω y : ℝ) =
      r.D.indicator (fun x => (max (v t ω x : ℝ) 0 + r.ξ)^γ - r.ξ^γ) y := by
  have hv : 0 ≤ (v t ω y : ℝ) := NNReal.coe_nonneg _
  have hp : 0 ≤ ((v t ω y : ℝ) + r.ξ)^γ - r.ξ^γ :=
    sub_nonneg.mpr (Real.rpow_le_rpow r.positive.le (le_add_of_nonneg_left hv) hg)
  by_cases hy : y ∈ r.D
  · simp only [SHEClosed.Actual.amplitude,Regularization.scheme,hy,ite_true,
      Real.coe_toNNReal _ hp,Set.indicator_of_mem,max_eq_left hv]
  · simp [SHEClosed.Actual.amplitude,Regularization.scheme,hy]

/-- Use the driver at one start for all starts, preserving all marginals. -/
theorem actual_laplace_order (ok : Admissible α γ) : LaplaceOrder.{u} α γ := by
  intro r T ht K hs f L hf hd hfin
  obtain ⟨Ω,m,P,ip,F,iF,jF,d,_,_,_,_⟩ := hs 0
  let _ := m
  let _ := ip
  let _ := iF
  let _ := jF
  let b : Strong.Fixed α := ⟨r.ξ,r.positive,r.D,r.interval,r.bounded,r.full⟩
  have h : ∀ μ : State, ∃ (X : Paths.Process Ω) (v : Paths.Field Ω),
      SchemePath d b.scheme γ μ X v ∧ P.map (X T) = K μ := by
    intro μ
    obtain ⟨X,v,q,_⟩ := all_starts_B106 d r ok μ
    exact ⟨X,v,q,(hs.map_B106 ok q).symm⟩
  refine (DualOrder.terminal_order_actual (d:=d) (b:=b) ok ht h).1 f hf.nonneg
    ⟨L,hf.bound⟩ ?_ hfin
  intro ε hε
  have tail : ∀ᶠ x in cocompact ℝ, f x < ε := hd.eventually (gt_mem_nhds hε)
  obtain ⟨R,hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact tail 0
  refine ⟨R+1,?_⟩
  rintro g hg x hx
  rw [Set.mem_singleton_iff] at hg
  subst g
  have hn : x ∉ Metric.closedBall (0:ℝ) R := by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    linarith
  exact le_of_lt (hR hn)

/-- A single positive constant works for all regularizations and all
perturbations in the closed unit interval. -/
theorem uniform_actual (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (C₂ : ℝ) :
    ∃ b : ℝ, 0 < b ∧
      ∀ r : Regularization α, ∀ K : Terminal, SchemeTerminal.{u} r γ 1 K →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 1 → b * mass ν ≤ delta K (modified H ε) μ ν :=
  uniform_of_order.{u} ha hg hH C₂ (actual_laplace_order ⟨ha.1,ha.2,hg.1,hg.2⟩)

/-- Literal original statement on the ordinary laws at time one. -/
theorem modified_first_visit_increment
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₂ : 0 ≤ C₂) :
    ∃ ε₀ c ξ R : ℝ, 0 < ε₀ ∧ 0 < c ∧ 0 < ξ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ → Icc (-R) R ⊆ r.D →
      ∀ K : Terminal, SchemeTerminal.{u} r γ 1 K →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 ε₀ →
      ∀ f : ℝ → ℝ, f = (fun x => (Metric.ball (0:ℝ) 1).indicator
        (fun _ => (1:ℝ)) x + ε * heatKernel H x) →
      c * mass ν ≤ value K f μ - value K f (μ + ν) :=
  modified_first_visit_increment_of_order.{u} ha hg hH hC₂
    (actual_laplace_order ⟨ha.1,ha.2,hg.1,hg.2⟩)

/-- No family of terminal laws is required as input. Each of the two
ordinary solutions can live on its own filtered probability space. -/
theorem modified_first_visit_paths
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (C₂ : ℝ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ r : Regularization α, ∀ μ ν : State,
      (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
    ∀ ε : ℝ, ε ∈ Icc 0 1 →
    ∀ (Ω Λ : Type u) (m : MeasurableSpace Ω) (n : MeasurableSpace Λ)
      (P : Measure Ω) (Q : Measure Λ) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (F : Filtration ℝ≥0 m) (G : Filtration ℝ≥0 n)
      (_ : F.IsComplete P) (_ : F.IsRightContinuous)
      (_ : G.IsComplete Q) (_ : G.IsRightContinuous)
      (d : ClockRoot.Driver P F α) (e : ClockRoot.Driver Q G α)
      (X : Paths.Process Ω) (Y : Paths.Process Λ) (a : Paths.Field Ω) (b : Paths.Field Λ),
      SchemePath d r.scheme γ μ X a → SchemePath e r.scheme γ (μ+ν) Y b →
      c * mass ν ≤
        (∫ ω, exp (-(∫ x, modified H ε x ∂(X 1 ω).toMeasure)) ∂P) -
        (∫ ω, exp (-(∫ x, modified H ε x ∂(Y 1 ω).toMeasure)) ∂Q) := by
  obtain ⟨c,hc,bound⟩ := uniform_actual.{u} ha hg hH C₂
  refine ⟨c,hc,?_⟩
  intro r μ ν hμ hν hz ε he Ω Λ m n P Q ip iq F G iF jF iG jG d e X Y a b hx hy
  have ok : Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  obtain ⟨K,hs,_⟩ := terminal_family_B106 d r ok 1
  have g := bound r K hs μ ν hμ hν hz ε he
  have hf := modified_test (show 0 < H from lt_of_lt_of_le (by norm_num) hH) he.1
  have mp : Measurable (payoff (modified H ε)) := hf.obs_meas.neg.exp
  have mx := ((scheme_data hx).adapted 1).mono (F.le 1) le_rfl
  have my := ((scheme_data hy).adapted 1).mono (G.le 1) le_rfl
  unfold delta value at g
  rw [hs.map_B106 ok hx,hs.map_B106 ok hy,
    integral_map mx.aemeasurable mp.aestronglyMeasurable,
    integral_map my.aemeasurable mp.aestronglyMeasurable] at g
  exact g

end Unified.Laplace30.Coarse.FirstVisit
