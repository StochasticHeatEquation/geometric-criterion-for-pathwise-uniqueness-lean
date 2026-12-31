import L13Envelope

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Innovations
open OrderChain.Rank (H act)
open OrderChain.Smooth (Frame)
open OrderChain.Discrete (Mesh)
open OrderChain.Propagation (Simple Criterion residual)
open OrderChain.Spatial (steps additions heat heat_contract)
open OrderChain.Refinement (Time Ito innovation fixed freeze single)
open Unified.LinearInputs16.Unique
set_option maxHeartbeats 750000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {W : SheTheorem.WhiteNoise P F} {q : Mesh P} {R : Frame}
   {A A' : Unified.Theory10.Heat} {Q : Unified.LinearInputs16.Rows A}
   {Q' : Unified.LinearInputs16.Rows A'} {hd : KernelDom Q} {hd' : KernelDom Q'}
   {g f : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H} {b : ℝ≥0 → Ω → ℝ → ℝ}

variable {c : Inputs R P} (h : Simple F q) (u : Mild R W q hd g b X c)

theorem variation_zero (p : Partition q) (a : Approximation q b) (l : Regular q X)
    (d : Diagonal hd) :
    Tendsto (variation h u) atTop (𝓝 0) := by
  have each (i : Fin R.width) : Tendsto (fun n => ‖combined h u n i‖ ^ 2) atTop (𝓝 0) := by
    obtain ⟨B,hB⟩ := combined_bound h u p a l i
    have hh := (dominated (fun n => combined h u n i) _ B hB
      (combined_limit h u p a l d i)).pow 2
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
    exact hh
  have he := tendsto_finsetSum Finset.univ (fun i _ => each i)
  rw [Finset.sum_const_zero] at he
  exact he.congr' (Eventually.of_forall fun n => (combined_norm h u n).symm)

variable {d : Inputs R P}

theorem finite_rank (h : Simple F q) (u : Mild R W q hd g b X c) (p : Partition q) (a : Approximation q b) (v : Mild R W q hd' f b Y d)
    (lx : Regular q X) (ly : Regular q Y) (dx : Diagonal hd) (dy : Diagonal hd')
    (ho : Spatial.domination Q Q') (hg : Spatial.density q g) (hf : Spatial.density q f)
    (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hle : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 q.horizon), 0 ≤ g ω r ∧ g ω r ≤ f ω r) :
    ∀ᵐ ω ∂P, 0 ≤ X q.horizon.toNNReal ω ∧ X q.horizon.toNNReal ω ≤ Y q.horizon.toNNReal ω :=
  same_W p h u v (variation_zero h u p a lx dx) (variation_zero h v p a ly dy)
    ho hg hf hstart hle

/-- Single-domain data for one approximation level. In particular,
    no joint coupling of random fields needs to be provided. -/
structure Level (R : Frame) (W : SheTheorem.WhiteNoise P F) (q : Mesh P)
    (hd : KernelDom Q) (b : ℝ≥0 → Ω → ℝ → ℝ) where
  field : ℝ≥0 → Ω → H
  forcing : Ω → ℝ → H
  data : Spatial.density q forcing
  coeff : Inputs R P
  eqn : Mild R W q hd forcing b field coeff
  regular : Regular q field

def run (p : Partition q) (h : Simple F q) (a : Approximation q b) (dx : Diagonal hd)
    (L : Level R W q hd b) : Discrete.Evolution R W q :=
  Propagation.evolution h (criterion p h L.eqn (variation_zero h L.eqn p a L.regular dx))

theorem data (p : Partition q) (h : Simple F q) (a : Approximation q b)
    (dx : Diagonal hd) (dy : Diagonal hd')
    (L : Level R W q hd b) (M : Level R W q hd' b) (ho : Spatial.domination Q Q')
    (hstart : ∀ᵐ ω ∂P, 0 ≤ L.field 0 ω ∧ L.field 0 ω ≤ M.field 0 ω)
    (hle : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 q.horizon),
      0 ≤ L.forcing ω r ∧ L.forcing ω r ≤ M.forcing ω r) :
    Discrete.DataOrder (run p h a dx L) (run p h a dy M) :=
  Spatial.data_order hd hd' ho L.data M.data hstart hle rfl rfl rfl rfl

end OrderChain.Innovations
#check OrderChain.Innovations.finite_rank
#print axioms OrderChain.Innovations.variation_zero
#print axioms OrderChain.Innovations.finite_rank
#print axioms OrderChain.Innovations.data
