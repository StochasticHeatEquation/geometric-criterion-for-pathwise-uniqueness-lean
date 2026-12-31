import Unified.ResolveBalance
import Unified.ResolveComparison
import Unified.ResolveWalsh
import Unified.ResolvePoissonTilt
import Unified.ResolveCondition

/-! The two actual driver classes enter the comparison with identical
analytic data. The moment constant is chosen before the probability space. -/
open MeasureTheory Set Filter Real SheTheorem
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve
open Shift Regular Stable

structure Parameters where
  a : ℝ
  j : ℝ
  q : ℝ
  C : ℝ≥0∞
  ha : 1 ≤ a
  ha' : a ≤ 2
  hj : 1 ≤ j
  hjq : j < q
  hqa : q < a
  hc : C < ∞

def white (γ : ℝ) (h : 1/2 ≤ γ ∧ γ < 1) : Parameters :=
  ⟨2,2*γ,γ+1,ENNReal.ofReal (Tail.gaussConst (γ+1)),by norm_num,le_rfl,
    by linarith [h.1],by linarith [h.2],by linarith [h.2],ENNReal.ofReal_lt_top⟩

def jump (b : Index) (γ : ℝ) (h : 1/b.val ≤ γ ∧ γ < 1) : Parameters := by
  have ha := zero_lt_one.trans b.property.1
  have hj := mul_lt_of_lt_one_right ha h.2
  refine ⟨b.val,b.val*γ,(b.val*γ+b.val)/2,jumpConstant b ((b.val*γ+b.val)/2),
    b.property.1.le,b.property.2.le,?_,by linarith,by linarith,jumpConstant_finite ..⟩
  rw [mul_comm]
  exact (div_le_iff₀ ha).mp h.1

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {X : Paths.Process Ω}
    {ξ : Ω → State} {γ : ℝ} {b : Index} {p : Parameters}

structure Evolution (p : Parameters) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (ξ : Ω → State) (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  paths : RandomPaths P F p.a ξ X u
  fixed : Fixed X P
  tilt : TiltEquation P F X u p.a p.j
  clock : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ z, Clock.power u p.j ω z ∂Clock.spaceTime T) < ∞
  moment : ∀ D τ, IsStoppingTime F τ → ValueBound P τ ξ X u D p.a p.j p.q p.C

variable [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F} {N : MarkedPRM b P F}

theorem white_evolution (h : WhiteStart W γ ξ X u) :
    Evolution (white γ h.1.admissible) P F ξ X u :=
  ⟨h.1.paths,h.2,h.tiltEquation,h.1.global_clock,
    fun D => Regular.Envelope.white_value h.1 D
      (by change (1:ℝ) ≤ γ+1; linarith [h.1.admissible.1])
      (by change γ+1 < 2; linarith [h.1.admissible.2])⟩

theorem jump_evolution (h : JumpStart N γ ξ X u) :
    Evolution (jump b γ h.1.admissible) P F ξ X u := by
  let p := jump b γ h.1.admissible
  refine ⟨h.1.paths,h.2,h.tiltEquation,h.1.global_clock,?_⟩
  intro D τ hτ T _ ε he x
  have hx := jump_smoothed_estimate h.1 T (lt_add_of_pos_right (T:ℝ) he.1) x hτ
    (p.hj.trans p.hjq.le) p.hqa one_pos
  simpa only [smoothWeight,div_one,add_sub_cancel_left] using! hx

def Bounded (ξ : Ω → State) (P : Measure Ω) (L : ℕ) :=
  ∀ᵐ ω ∂P, ((ξ ω).mass : ℝ) ≤ L

universe v
theorem uniform_bound (p : Parameters) {T : ℝ≥0} (ht : 0 < T) (L : ℕ) :
    ∃ A : ℝ≥0∞, A < ∞ ∧
      ∀ {Δ : Type v} [m : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
        {G : Filtration ℝ≥0 m} [G.IsComplete Q] [G.IsRightContinuous]
        {η : Δ → State} {Y : Paths.Process Δ} {v : Paths.Field Δ},
        Evolution p Q G η Y v → Bounded η Q L → ∀ᵐ x : ℝ ∂volume,
        (∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ω, (v s.toNNReal ω x : ℝ≥0∞)^p.q ∂Q) ≤ A := by
  obtain ⟨A,hA,he⟩ := Regular.Envelope.bound_uniform.{v} ht p.ha p.ha' p.hj p.hjq
    (p.hqa.trans_le p.ha') p.hc L
  exact ⟨A,hA,fun h hl => he h.paths h.fixed hl h.clock (h.moment T)⟩

theorem Evolution.uniform_moments (h : Evolution p P F ξ X u) {L : ℕ} (hl : Bounded ξ P L) :
    UniformMoments P u p.q := by
  intro T ht
  obtain ⟨A,hA,he⟩ := uniform_bound p ht L
  exact ⟨A,hA,he h hl⟩

end Unified.Resolve
