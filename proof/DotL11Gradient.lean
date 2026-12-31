import DotL11Shared
import DotL11Profile
import DotL11Parts

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


open scoped RealInnerProductSpace AnyRank.Stability
open AnyRank (Profile)
open AnyRank.Refinement (Ito Time)
open OrderChain.Rank (H)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {s t : ℝ≥0}

def gradient (K e R δ : ℝ) (T : ℝ≥0) (X : Paths.Process Ω) (l r : ℝ≥0)
    (ω : Ω) : H :=
  weight K e R δ T X l ω • profileH K e R ((T:ℝ)+δ-r)

theorem gradient_ok (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (hd : 0 < δ) (ht : s ≤ T) (t : ℝ≥0) :
    Measurable[F s] (gradient K e R δ T X s t) ∧
    MemLp (gradient K e R δ T X s t) 2 P := by
  have hm : Measurable[F s] (gradient K e R δ T X s t) :=
    (weight_meas sol hk hd ht).smul measurable_const
  refine ⟨hm,MemLp.of_bound (hm.mono (F.le s) le_rfl).aestronglyMeasurable
    ‖profileH K e R ((T:ℝ)+δ-t)‖ ?_⟩
  filter_upwards with ω
  rw [gradient,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le hk hd ht ω)

def projectionSum (K e R δ : ℝ) (T : ℝ≥0) (X : Paths.Process Ω)
    (p : TimeGrid s t) (W : Fin p.count → Ω → H) (ω : Ω) :=
  ∑ i, ⟪gradient K e R δ T X (p.left i) (p.right i) ω,W i ω⟫

def CellGraph (P : Measure Ω) (F : Filtration ℝ≥0 m)
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    (p : TimeGrid s t) (W : Fin p.count → Ω → H) : Prop :=
  ∀ i, ∃ (A : AnyRank.Profile) (U : AnyRank.Driver P F A)
    (c : Fin A.width → Time P), Ito A U (p.left i) (p.right i) c (W i)

theorem projection_increment (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (hd : 0 < δ) (ht : t ≤ T) {p : TimeGrid s t}
    {W : Fin p.count → Ω → H} (h : CellGraph P F p W) :
    Increment F P s t (projectionSum K e R δ T X p W) := by
  refine sum_read (Z:=fun i ω =>
    ⟪gradient K e R δ T X (p.left i) (p.right i) ω,W i ω⟫)
      (u:=p.left) (v:=p.right) (fun i => p.le_node i.val i.isLt.le)
      (fun i => p.node_le _ i.isLt) ?_
  intro i
  obtain ⟨A,U,c,hi⟩ := h i
  have hl : p.left i ≤ T := (p.node_le _ i.isLt.le).trans ht
  obtain ⟨hm,h2⟩ := gradient_ok (e:=e) (R:=R) sol hk hd hl (p.right i)
  exact gradient_read (p.ordered i.val i.isLt) hm h2 hi.right hi.mem hi.centered

theorem gaussian_steps (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (hd : 0 < δ) (ht : t ≤ T) {n : ℕ}
    (p : ℕ → TimeGrid s t) (W : ∀ j, Fin (p j).count → Ω → H)
    (B : ℕ → Ω → ℝ)
    (hg : ∀ j, CellGraph P F (p j) (W j))
    (hu : UniformIntegrable (fun j => projectionSum K e R δ T X (p j) (W j)) 1 P)
    (he : StepErrors P r γ K e R δ T X a n s t p B
      (fun j => projectionSum K e R δ T X (p j) (W j)) 0) :
    StepWitness P F r γ K e R δ T X a n s t := by
  refine ⟨p,B,_,0,?_,?_,he⟩
  · intro j
    simpa only [Pi.zero_apply,add_zero] using
      (projection_increment (e:=e) (R:=R) sol hk hd ht (hg j))
  · simpa only [Pi.zero_apply,add_zero] using hu

/- In the jump case only the combined compensated exponential is tested.
The linear and nonlinear summands need not be square integrable. -/
theorem marked_steps (hst : s ≤ t) {n : ℕ}
    (p : ℕ → TimeGrid s t) (B L N : ℕ → Ω → ℝ)
    (M : ℕ → ℝ≥0 → Ω → ℝ) (hm : ∀ j, Martingale (M j) F P)
    (hrep : ∀ j, (fun ω => L j ω + N j ω) =ᵐ[P] (fun ω => M j t ω - M j s ω))
    (hu : UniformIntegrable (fun j ω => M j t ω - M j s ω) 1 P)
    (he : StepErrors P r γ K e R δ T X a n s t p B L N) :
    StepWitness P F r γ K e R δ T X a n s t := by
  refine ⟨p,B,L,N,?_,?_,he⟩
  · exact fun j => replace_ae (compensated_read (hm j) hst) (hrep j)
  · exact hu.ae_eq (fun j => (hrep j).symm)

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
