import L13GApprox

/- The local finite-rank equation no longer refers to a grid. The
   stochastic integrals are completions of actual elementary sums. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.Innovations
open Unified.Theory10
open OrderChain.Rank (H act)

open AnyRank.Discrete (Mesh)
open AnyRank.Propagation (Simple Criterion residual)
open AnyRank.Spatial (steps additions)
open OrderChain.Spatial (heat heat_contract source)
open AnyRank.Refinement (Time Ito innovation fixed freeze single)
open Unified.LinearInputs16.Unique
set_option maxHeartbeats 750000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {W : Driver P F R} {q : Mesh P}
   {A A' : Unified.Theory10.Heat} {Q : Unified.LinearInputs16.Rows A}
   {Q' : Unified.LinearInputs16.Rows A'} {hd : KernelDom Q} {hd' : KernelDom Q'}
   {g f : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H} {b : ℝ≥0 → Ω → ℝ → ℝ}


variable {T : ℝ≥0} {L : ℝ} {D : Set ℝ}

def common (P : Measure Ω) (T : ℝ≥0) (hb : Multiplier F D b L) :=
  Delayed.mesh P T hb.pred hb.nonneg hb.bound

/-- A finite-rank mild equation over every deterministic subinterval.
    The state and coefficient hypotheses are local to one domain. -/
structure Solution (R : Profile) (W : Driver P F R) (T : ℝ≥0)
    (hd : KernelDom Q) (g : Ω → ℝ → H) (b : ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → Ω → H) : Prop where
  adapted : ∀ s, s ≤ T → Measurable[F s] (X s)
  mem : ∀ s, s ≤ T → MemLp (X s) 2 P
  continuous : ∃ x : ℝ≥0 → Refinement.Random P,
    (∀ s, s ≤ T → ⇑(x s) =ᵐ[P] X s) ∧ ContinuousOn x (Icc 0 T)
  density : ∀ᵐ ω ∂P, Measurable (g ω) ∧ MemLp (g ω) 2 (volume.restrict (Ioc (0:ℝ) (T:ℝ)))
  increment : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
    ∃ c : Fin R.width → Time P, (∀ i, ∀ᵐ r ∂volume, ⇑(c i r) =ᵐ[P] integrand R hd b X s t i r) ∧
      Ito R W s t c (innovation (heat hd s t) (fun ω => source hd (s:ℝ) (t:ℝ) (g ω)) (X s) (X t))

lemma mesh_time (P : Measure Ω) (T : ℝ≥0) (hb : Multiplier F D b L) (n j : ℕ) :
    atNode (common P T hb) n j ≤ T :=
  (in_time (common P T hb) n j).2.trans
    (show ((T:ℝ).toNNReal ≤ T) from Real.toNNReal_coe.le)

lemma Solution.inputs (hb : Multiplier F D b L) (u : Solution R W T hd g b X) :
    ∃ c : Inputs R P, Mild R W (common P T hb) hd g b X c := by
  let q := common P T hb
  have each (n j : ℕ) : ∃ c : Fin R.width → Time P,
      (∀ i, ∀ᵐ r ∂volume, ⇑(c i r) =ᵐ[P] integrand R hd b X (atNode q n j)
        (atNode q n (j+1)) i r) ∧
      Ito R W (atNode q n j) (atNode q n (j+1)) c (delta q hd g X n j) := by
    have ht : atNode q n j ≤ atNode q n (j+1) :=
      Real.toNNReal_mono (Delayed.mono T.coe_nonneg n j)
    obtain ⟨c,hc,hi⟩ := u.increment _ _ ht (mesh_time P T hb n (j+1))
    refine ⟨c,hc,?_⟩
    change Ito R W (atNode q n j) (atNode q n (j+1)) c
      (innovation (heat hd (atNode q n j) (atNode q n (j+1))) (fun ω =>
        source hd (atNode q n j) (atNode q n (j+1)) (g ω)) (X (atNode q n j))
          (X (atNode q n (j+1)))) at hi
    simp only [node] at hi
    exact hi
  choose c hc using each
  exact ⟨c,⟨fun n j _ => u.adapted _ (mesh_time P T hb n j),
    fun n j _ => u.mem _ (mesh_time P T hb n j)⟩,fun n j _ => (hc n j).1,fun n j _ => (hc n j).2⟩

def level (hb : Multiplier F D b L) (u : Solution R W T hd g b X) :
    Level R W (common P T hb) hd b where
  field := X
  forcing := g
  data := u.density
  coeff := (u.inputs hb).choose
  eqn := (u.inputs hb).choose_spec
  regular := by
    let x := u.continuous.choose
    obtain ⟨hx,hc⟩ := u.continuous.choose_spec
    refine ⟨x,?_,?_⟩
    · exact fun r hr => hx r (hr.2.trans (show (T:ℝ).toNNReal ≤ T from Real.toNNReal_coe.le))
    change ContinuousOn x (Icc 0 (T:ℝ).toNNReal)
    rw [Real.toNNReal_coe]
    exact hc

theorem comparison (hb : Multiplier F D b L) (u : Solution R W T hd g b X)
    (v : Solution R W T hd' f b Y) (dx : Diagonal hd) (dy : Diagonal hd')
    (ho : OrderChain.Spatial.domination Q Q') (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hle : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ f ω r) :
    ∀ᵐ ω ∂P, 0 ≤ X T ω ∧ X T ω ≤ Y T ω := by
  let A := level hb u
  let B := level hb v
  have he := finite_rank (Delayed.simple P T hb.pred hb.nonneg hb.bound) A.eqn (Delayed.partition P T hb.pred hb.nonneg hb.bound) (Delayed.approximation P T hb.pred hb.nonneg hb.bound) B.eqn A.regular B.regular
    dx dy ho A.data B.data hstart hle
  change ∀ᵐ ω ∂P, 0 ≤ X (T:ℝ).toNNReal ω ∧ X (T:ℝ).toNNReal ω ≤ Y (T:ℝ).toNNReal ω at he
  rw [Real.toNNReal_coe] at he
  exact he

end AnyRank.Innovations
#check AnyRank.Innovations.comparison
#print axioms AnyRank.Innovations.Solution.inputs
#print axioms AnyRank.Innovations.comparison
