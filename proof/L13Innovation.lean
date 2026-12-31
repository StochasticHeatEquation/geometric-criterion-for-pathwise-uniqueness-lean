import L13Closure
import L13Freeze

/- Reconstruct all four defect estimates from the mild innovation
   and an L² approximation of its integrands on the given mesh. -/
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

def atNode (q : Mesh P) (n j : ℕ) := (q.time n j).toNNReal

def sample (q : Mesh P) (X : ℝ≥0 → Ω → H) (n j : ℕ) := X (atNode q n j)

structure Partition (q : Mesh P) : Prop where
  start : ∀ n, atNode q n 0 = 0
  stop : ∀ n, atNode q n (q.N n) = q.horizon.toNNReal

structure Local (F : Filtration ℝ≥0 m) (q : Mesh P) (X : ℝ≥0 → Ω → H) : Prop where
  adapted : ∀ n j, j < q.N n → Measurable[F (atNode q n j)] (sample q X n j)
  mem : ∀ n j, j < q.N n → MemLp (sample q X n j) 2 P

def frozen (R : Frame) (h : Simple F q) (hd : KernelDom Q) (l : Local F q X)
    (n j : ℕ) (hj : j < q.N n) : Refinement.Frozen R P F (atNode q n j) :=
  freeze (h.bounds R hj).choose_spec (S:=steps hd q n j) (heat_contract hd _ _)
    (l.adapted n j hj) (l.mem n j hj)

def coarse (R : Frame) (h : Simple F q) (hd : KernelDom Q) (l : Local F q X)
    (n j : ℕ) : Fin R.width → Time P :=
  if hj : j < q.N n then fixed (frozen R h hd l n j hj) (atNode q n (j+1)) else 0

def delta (q : Mesh P) (hd : KernelDom Q) (g : Ω → ℝ → H) (X : ℝ≥0 → Ω → H) (n j : ℕ) :=
  innovation (steps hd q n j) (fun ω => additions hd q g ω n j)
    (sample q X n j) (sample q X n (j+1))

def integrand (R : Frame) (hd : KernelDom Q) (b : ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → Ω → H)
    (s t : ℝ≥0) (i : Fin R.width) (r : ℝ) (ω : Ω) : H :=
  if r ∈ Ioc (s:ℝ) (t:ℝ) then
    heat hd r.toNNReal t
      (act (fun y => Real.sqrt 2 * b r.toNNReal ω y * R.e i y) (X r.toNNReal ω))
  else 0

abbrev Inputs (R : Frame) (P : Measure Ω) := ℕ → ℕ → Fin R.width → Time P

structure Mild (R : Frame) (W : SheTheorem.WhiteNoise P F) (q : Mesh P)
    (hd : KernelDom Q) (g : Ω → ℝ → H) (b : ℝ≥0 → Ω → ℝ → ℝ)
    (X : ℝ≥0 → Ω → H) (c : Inputs R P) : Prop where
  localData : Local F q X
  formula : ∀ n j, j < q.N n → ∀ i, ∀ᵐ r ∂volume,
    ⇑(c n j i r) =ᵐ[P] integrand R hd b X (atNode q n j) (atNode q n (j+1)) i r
  equation : ∀ n j, j < q.N n → Ito R W (atNode q n j) (atNode q n (j+1))
    (c n j) (delta q hd g X n j)

variable {c d : Inputs R P}

def variation (h : Simple F q) (u : Mild R W q hd g b X c) (n : ℕ) :=
  ∑ j ∈ Finset.range (q.N n), ∑ i, ‖(coarse R h hd u.localData n j - c n j) i‖ ^ 2

theorem cell (h : Simple F q) (u : Mild R W q hd g b X c) (n j : ℕ) (hj : j < q.N n) :
    Ito R W (atNode q n j) (atNode q n (j+1)) (coarse R h hd u.localData n j - c n j)
      (residual R W q hd g (sample q X) n j) := by
  let z := frozen R h hd u.localData n j hj
  have he : residual R W q hd g (sample q X) n j =
      single z W (atNode q n (j+1)) - delta q hd g X n j := by
    funext ω
    exact Refinement.identity W (h.bounds R hj).choose_spec
      (S:=steps hd q n j) (heat_contract hd _ _)
      (u.localData.adapted n j hj) (u.localData.mem n j hj)
      (fun w => additions hd q g w n j) (sample q X n (j+1)) (atNode q n (j+1)) ω
  rw [he,coarse,dite_eq_left hj]
  exact (u.equation n j hj).sub z (Real.toNNReal_mono (q.mono n j hj))

theorem criterion (p : Partition q) (h : Simple F q) (u : Mild R W q hd g b X c)
    (hv : Tendsto (variation h u) atTop (𝓝 0)) :
    Criterion R W q hd g (X 0) (sample q X) (X q.horizon.toNNReal) := by
  refine ⟨fun n => congrArg X (p.start n), fun n => congrArg X (p.stop n),
    fun n j hj => (cell h u n j hj).right,fun n j hj => (cell h u n j hj).mem,
    fun n j hj => (cell h u n j hj).centered,?_⟩
  have hh := hv.const_mul (2:ℝ)
  rw [mul_zero] at hh
  apply hh.congr'
  refine Eventually.of_forall fun n => ?_
  change (2:ℝ) * variation h u n = ∑ j ∈ Finset.range (q.N n),
    2 * Stability.ms P (residual R W q hd g (sample q X) n j)
  rw [variation,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(cell h u n j (Finset.mem_range.mp hj)).isometry]

theorem same_W (p : Partition q) (h : Simple F q) (u : Mild R W q hd g b X c)
    (v : Mild R W q hd' f b Y d)
    (hu : Tendsto (variation h u) atTop (𝓝 0)) (hv : Tendsto (variation h v) atTop (𝓝 0))
    (ho : Spatial.domination Q Q') (hg : Spatial.density q g) (hf : Spatial.density q f)
    (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hle : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 q.horizon), 0 ≤ g ω r ∧ g ω r ≤ f ω r) :
    ∀ᵐ ω ∂P, 0 ≤ X q.horizon.toNNReal ω ∧ X q.horizon.toNNReal ω ≤ Y q.horizon.toNNReal ω :=
  Propagation.compare h (criterion p h u hu) (criterion p h v hv) ho hg hf hstart hle

end OrderChain.Innovations
#check OrderChain.Innovations.same_W
#print axioms OrderChain.Innovations.cell
#print axioms OrderChain.Innovations.same_W
