import SHEUnified.K2.MarkedClock
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight

variable {T k : ℕ} {a γ : ℝ} {δ : Index}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {v : Paths.Field Ω}

variable {N : Set Plane → Ω → ℕ}
  {G : Lp (H T) 2 (P.prod (Clock.spaceTime T))}
  {J : ℕ → Lp (H T) 2 (P.prod (Clock.spaceTime T))}
  {Z : ℕ → Lp (H T) 2 P}

/-- Common refinements are elementary. The only norm convergence input is
on the integrands. In particular convergence of the integrals in L²
and membership of the limiting pair in the graph are conclusions. -/
theorem count_graph_exists [IsProbabilityMeasure P] (hk : 0 < k)
    (step : ∀ j, SimpleCount P (Clock.spaceTime T) T k N (J j) (Z j))
    (diff : ∀ i j, SimpleCount P (Clock.spaceTime T) T k N (J i-J j) (Z i-Z j))
    (hJ : Tendsto J atTop (𝓝 G)) :
    ∃ Y : Lp (H T) 2 P, Tendsto Z atTop (𝓝 Y) ∧
      (G,Y) ∈ closure {q | SimpleCount P (Clock.spaceTime T) T k N q.1 q.2} := by
  have hc : CauchySeq Z := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨r,hr⟩ := Metric.cauchySeq_iff.mp hJ.cauchySeq (ε/2) (half_pos hε)
    refine ⟨r,fun i hi j hj => ?_⟩
    have he := (cells_moments (of_countSum hk (simple_count_sum hk (diff i j)))).2
    have lt := hr i hi j hj
    rw [dist_eq_norm] at lt ⊢
    have small : ‖J i - J j‖ ^ 2 < (ε/2)^2 :=
      pow_lt_pow_left₀ lt (norm_nonneg _) (by norm_num)
    nlinarith [sq_nonneg ε]
  obtain ⟨Y,hY⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨Y,hY,mem_closure_iff_seq_limit.mpr ⟨fun j => (J j,Z j),step,hJ.prodMk_nhds hY⟩⟩

/-- An ordinary linear space of elementary integrands suffices. No separate
difference estimates, isometry, closedness or continuity of I are inputs. -/
theorem count_graph_of_linear_steps [IsProbabilityMeasure P] (hk : 0 < k)
    (E : Submodule ℝ (Lp (H T) 2 (P.prod (Clock.spaceTime T))))
    (I : E →ₗ[ℝ] Lp (H T) 2 P)
    (step : ∀ x : E, SimpleCount P (Clock.spaceTime T) T k N x.val (I x))
    (hG : G ∈ closure (E : Set (Lp (H T) 2 (P.prod (Clock.spaceTime T))))) :
    ∃ Y : Lp (H T) 2 P,
      (G,Y) ∈ closure {q | SimpleCount P (Clock.spaceTime T) T k N q.1 q.2} := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hG
  let X : ℕ → E := fun j => ⟨f j,hf j⟩
  have hd (i j : ℕ) : SimpleCount P (Clock.spaceTime T) T k N
      (f i - f j) (I (X i) - I (X j)) := by
    rw [← map_sub]
    exact step (X i - X j)
  obtain ⟨Y,_,h⟩ := count_graph_exists hk (J:=f) (Z:=fun i => I (X i))
    (fun i => step (X i)) hd ht
  exact ⟨Y,h⟩

/-- Identify the particular probability limit with the graph element. -/
theorem count_graph_limit [IsProbabilityMeasure P] (hk : 0 < k)
    (step : ∀ j, SimpleCount P (Clock.spaceTime T) T k N (J j) (Z j))
    (diff : ∀ i j, SimpleCount P (Clock.spaceTime T) T k N (J i-J j) (Z i-Z j))
    (hJ : Tendsto J atTop (𝓝 G)) {M : Ω → H T}
    (hy : TendstoInMeasure P (fun j ω => Z j ω) atTop M) :
    ∃ Y : Lp (H T) 2 P, (Y : Ω → H T) =ᵐ[P] M ∧
      (G,Y) ∈ closure {q | SimpleCount P (Clock.spaceTime T) T k N q.1 q.2} := by
  obtain ⟨Y,hY,hi⟩ := count_graph_exists hk step diff hJ
  exact ⟨Y,tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hY) hy,hi⟩

theorem count_equation_from_steps [IsProbabilityMeasure P] {μ : FiniteMeasure ℝ}
    {b : Scheme 2} {hk : 0 < k}
    (hG : ∀ᵐ p ∂P.prod (Clock.spaceTime T), G p =
      (coefficient b γ k p.2.2 (v p.2.1.toNNReal p.1 p.2.2)).toReal •
        kernel T p.2.1.toNNReal p.2.2)
    (step : ∀ j, SimpleCount P (Clock.spaceTime T) T k N (J j) (Z j))
    (diff : ∀ i j, SimpleCount P (Clock.spaceTime T) T k N (J i-J j) (Z i-Z j))
    (hJ : Tendsto J atTop (𝓝 G))
    (hy : TendstoInMeasure P (fun j ω => Z j ω) atTop
      (fun ω => X T v ω - deterministic T μ hk)) :
    CountEquation P N μ b hk γ v T := by
  obtain ⟨Y,hY,hI⟩ := count_graph_limit hk step diff hJ hy
  apply count_of_closure hG hI
  filter_upwards [hY] with ω hw
  rw [hw,add_sub_cancel]

end SHEUnified.K2

#check SHEUnified.K2.count_graph_exists
#print axioms SHEUnified.K2.count_graph_exists
#check SHEUnified.K2.count_graph_of_linear_steps
#print axioms SHEUnified.K2.count_graph_of_linear_steps
#check SHEUnified.K2.count_graph_limit
#print axioms SHEUnified.K2.count_graph_limit
#check SHEUnified.K2.count_equation_from_steps
#print axioms SHEUnified.K2.count_equation_from_steps
