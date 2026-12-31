import L13Adapt

/- A criterion expressed entirely in terms of the target and physical
   data. Its hypotheses make no reference to the Euler trials. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Propagation
open OrderChain.Rank (H)
open OrderChain.Stability
open OrderChain.Smooth (Frame)
open OrderChain.Discrete (Mesh Evolution)
open OrderChain.Spatial (steps additions)
open Unified.LinearInputs16.Unique
set_option maxHeartbeats 800000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {W : SheTheorem.WhiteNoise P F} {q : Mesh P} {R : Frame}
   {A A' : Unified.Theory10.Heat} {Q : Unified.LinearInputs16.Rows A}
   {Q' : Unified.LinearInputs16.Rows A'} {hd : KernelDom Q} {hd' : KernelDom Q'}
   {g f : Ω → ℝ → H} {x u y v : Ω → H} {V Y : ℕ → ℕ → Ω → H}

structure Simple (F : Filtration ℝ≥0 m) (q : Mesh P) : Prop where
  joint : ∀ n j, j < q.N n → Measurable[(F (q.time n j).toNNReal).prod (borel ℝ)]
    (fun p : Ω × ℝ => q.b p.1 n j p.2)
  bound : ∀ ω n j y, |q.b ω n j y| ≤ q.L

lemma Simple.bounds (c : Simple F q) (R : Frame) {n j : ℕ} (hj : j < q.N n) :
    ∃ L, Bounds F R (q.time n j).toNNReal L (fun ω => Grid.g R q.b ω n j) := by
  obtain ⟨M,hM,he⟩ := R.uniform
  have hL := q.nonneg
  refine ⟨Real.sqrt 2 * q.L * M,by positivity,?_,?_⟩
  · intro i
    have hh := c.joint n j hj
    let : MeasurableSpace Ω := F (q.time n j).toNNReal
    exact (measurable_const.mul hh).mul ((R.meas i).comp measurable_snd)
  intro ω i y
  rw [Grid.g,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (c.bound ω n j y) (Real.sqrt_nonneg _))
    (he i y) (abs_nonneg _) (by positivity)

abbrev residual (R : Frame) (W : SheTheorem.WhiteNoise P F) (q : Mesh P) (hd : KernelDom Q)
    (g : Ω → ℝ → H) (V : ℕ → ℕ → Ω → H) :=
  lag R W q.time q.b (steps hd q) (additions hd q g) V

structure Criterion (R : Frame) (W : SheTheorem.WhiteNoise P F) (q : Mesh P)
    (hd : KernelDom Q) (g : Ω → ℝ → H) (x : Ω → H) (V : ℕ → ℕ → Ω → H) (u : Ω → H) : Prop where
  initial : ∀ n, V n 0 = x
  terminal : ∀ n, V n (q.N n) = u
  right : ∀ n j, j < q.N n → Measurable[F (q.time n (j+1)).toNNReal]
    (residual R W q hd g V n j)
  square : ∀ n j, j < q.N n → MemLp (residual R W q hd g V n j) 2 P
  centered : ∀ n j, j < q.N n → Centered F (q.time n j).toNNReal P (residual R W q hd g V n j)
  consistent : Tendsto (fun n => ∑ j ∈ Finset.range (q.N n),
    2 * ms P (residual R W q hd g V n j)) atTop (𝓝 0)

theorem check (c : Simple F q) (h : Criterion R W q hd g x V u) :
    Consistency R W q.time q.b (steps hd q) (additions hd q g) x V q.N u := by
  let D := error R W q.time q.b (steps hd q) (additions hd q g) x V
  have all (n j : ℕ) (hj : j ≤ q.N n) :
      Measurable[F (q.time n j).toNNReal] (D n j) ∧ MemLp (D n j) 2 P := by
    induction j with
    | zero =>
      have hz : D n 0 = 0 := by
        change x - V n 0 = 0
        rw [h.initial,sub_self]
      rw [hz]
      exact ⟨measurable_const,MemLp.zero⟩
    | succ j ih =>
      obtain ⟨L,hb⟩ := c.bounds R (n:=n) (j:=j) hj
      have h1 := ih (Nat.le_of_succ_le hj)
      refine transport W (Real.toNNReal_mono (q.mono n j hj)) hb
        (S:=steps hd q n j) (Spatial.heat_contract hd _ _) h1.1 h1.2
        (h.right n j hj) (h.square n j hj) ?_
      intro ω
      exact decompose R W (steps hd q n j) (s:=(q.time n j).toNNReal)
        (t:=(q.time n (j+1)).toNNReal)
        (x:=trial R W q.time q.b (steps hd q) (additions hd q g) x n j)
        (x':=trial R W q.time q.b (steps hd q) (additions hd q g) x n (j+1))
        (v:=V n j) (v':=V n (j+1)) (a:=fun z => additions hd q g z n j)
        ω (hb.spatial ω) (hb.bound ω) rfl
  refine ⟨h.initial,h.terminal,fun _ _ _ => Spatial.heat_contract hd _ _,
    fun n j hj => (all n j hj.le).1,?_,fun n j hj => (all n j hj).2,
    h.square,h.centered,h.consistent⟩
  intro n j hj i
  obtain ⟨L,hb⟩ := c.bounds R hj
  exact hb.adapt _ (all n j hj.le).1 i

def evolution (c : Simple F q) (h : Criterion R W q hd g x V u) : Evolution R W q :=
  ⟨steps hd q,additions hd q g,x,V,u,check c h⟩

theorem compare (c : Simple F q) (h : Criterion R W q hd g x V u)
    (k : Criterion R W q hd' f y Y v)
    (ho : Spatial.domination Q Q') (hg : Spatial.density q g) (hf : Spatial.density q f)
    (hstart : ∀ᵐ ω ∂P, 0 ≤ x ω ∧ x ω ≤ y ω)
    (hle : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 q.horizon), 0 ≤ g ω r ∧ g ω r ≤ f ω r) :
    ∀ᵐ ω ∂P, 0 ≤ u ω ∧ u ω ≤ v ω :=
  Discrete.same_W (Spatial.data_order hd hd' ho (U:=evolution c h) (V:=evolution c k)
    hg hf hstart hle rfl rfl rfl rfl)

end OrderChain.Propagation
#check OrderChain.Propagation.compare
#print axioms OrderChain.Propagation.check
#print axioms OrderChain.Propagation.compare
