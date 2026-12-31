import DotL11ToVisits
import Unified.Laplace30.ShortLaplaceProof
import Unified.Laplace30.WindowHeat

/- Ordinary tests on one physical pair. The half-test divides both
the ball mass and the heat price by two. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair
open Local16
open Local17.Physical (powerIndex)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right
universe w j i
variable {α γ H C₂ c C R B U : ℝ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
open Laplace30 (Test obs ofFixed terminal_family_B106 scheme_data payoff)
open Laplace30.Coarse (perturbed perturbed_obs perturbed_test perturbed_decay fullObservation)
open DotIntegrals.Localized (horizon)

theorem pole_zero (h : ℝ) (μ : State) :
    heat h 0 μ = ∫ y, heatKernel h y ∂μ.toMeasure := by
  simp only [heat,HeatStart.evolve,zero_sub,heatKernel_neg]

theorem full_at_zero {r η h ε : ℝ} (hη : 0 < η) (hh : 0 < h) (μ : State) :
    obs (perturbed r η h ε) μ = mass (ball 0 r) μ / η + ε * heat h 0 μ := by
  rw [perturbed_obs hη hh,fullObservation,mass,L11.open_ball,pole_zero]
  rfl

theorem short_test (f : State → ℝ)
    (hf : (∃ a : ℝ, 0 < a ∧ f = cutTest a) ∨
      (∃ r ε η : ℝ, 8 ≤ r ∧ 0 < ε ∧ η ∈ Ioc (0:ℝ) 1 ∧ f = halfTest r ε η)) :
    ∃ r η ε : ℝ, 0 < η ∧ 0 ≤ ε ∧ f = obs (perturbed r η 2 ε) := by
  rcases hf with ⟨a,ha,rfl⟩|⟨r,ε,η,_,he,hn,rfl⟩
  · refine ⟨1,a,0,ha,le_rfl,?_⟩
    funext μ
    rw [full_at_zero ha (by norm_num : (0:ℝ) < 2),zero_mul,add_zero]
    rfl
  · refine ⟨r,2*η,ε/2,mul_pos (by norm_num) hn.1,by positivity,?_⟩
    funext μ
    rw [full_at_zero (mul_pos (by norm_num : (0:ℝ) < 2) hn.1) (by norm_num : (0:ℝ) < 2)]
    unfold halfTest full wide
    have hη := hn.1
    field_simp

/-- Leading constant before all slots, tests, regularizations and starts. -/
theorem short_physical (ok : RootAux.Admissible α γ) :
    ∃ L, 1 ≤ L ∧ ShortInput.{w} α γ (powerIndex α γ + 1/2) L := by
  obtain ⟨L,hL,_,ordinary,_⟩ :=
    Laplace30.ShortTransfer.short_laplace_joint.{w} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩
  refine ⟨L,hL,?_⟩
  intro s hs f hf δ hd
  obtain ⟨r,η,ε,hη,he,rfl⟩ := short_test f hf
  have ht : (0:ℝ) < 2 := by norm_num
  let g := perturbed r η 2 ε
  have test : ∀ z ∈ ({g} : Set (ℝ → ℝ)), Test z (Laplace30.Coarse.cap η 2 ε) := by
    intro z hz
    rw [show z = g from hz]
    exact perturbed_test hη ht he r
  obtain ⟨ξ,K,hξ,hK,h⟩ := ordinary s (zero_lt_one.trans_le hs.1)
    {g} _ test (perturbed_decay ht he r η) δ hd
  refine ⟨ξ,K,hξ,hK,?_⟩
  intro t b _
  exact (h (ofFixed t.b) b.2.1 b.2.2 t.Ω t.P t.F t.d g (mem_singleton _)
    t.μ t.ν t.X t.Y t.v t.v' t.x t.y).2

end Unified.VisitPair
