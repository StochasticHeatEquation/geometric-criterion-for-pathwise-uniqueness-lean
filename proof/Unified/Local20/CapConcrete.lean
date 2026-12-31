import Unified.Local20.CapImpulse

/-! The whole-line finite-band input with the physical time-space
measure, bounded active region, adapted density and stopping-time sources. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Cap
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {U : Set ℝ} {B : ℝ} {c H : ℝ≥0 → Ω → ℝ → ℝ}

theorem coefficient (P : Measure Ω) (pc : PredictableField F c)
    (hc : ∀ s ω y, c s ω y ∈ Icc (0:ℝ) B) : Coefficient P B (view c) :=
  ⟨ae_of_all _ (Couple.Lip.slice_meas (show Tail.Pred F c from pc)),
    ae_of_all _ fun _ => ae_of_all _ fun _ => hc _ _ _⟩

theorem support (P : Measure Ω) (hu : Bornology.IsBounded U)
    (hs : ∀ s ω y, y ∉ U → c s ω y = 0) :
    ∃ R : ℝ, 0 ≤ R ∧ Supported P R (view c) := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hu
  refine ⟨max r 0,le_max_right _ _,ae_of_all _ fun ω => ae_of_all _ fun y hy => hs _ _ _ ?_⟩
  intro h
  have hl : |y.2| ≤ r := by simpa [Metric.mem_closedBall] using hr h
  exact hy.not_ge (hl.trans (le_max_left _ _))

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {k : Cut}
    {κ : Type*} [Countable κ] {d : HilbertBasis κ ℝ Conv.Space}
    {Z : ℝ≥0 → Ω → Conv.Space} {ξ : Ω → FiniteMeasure ℝ}
    {q : Ω × ℝ≥0 × ℝ → ℝ} {n : ℕ} {τ : Fin n → Ω → WithTop ℝ≥0}
    {η : Fin n → Ω → FiniteMeasure ℝ}

/-- The density receives only the strict predecessors of the noise time.
This conclusion concerns the given predictable density, not a terminal state. -/
theorem concrete_positive (hu : Bornology.IsBounded U) (hB : 0 ≤ B)
    (pc : PredictableField F c) (hc : ∀ s ω y, c s ω y ∈ Icc (0:ℝ) B)
    (hs : ∀ s ω y, y ∉ U → c s ω y = 0)
    (_hξ : Measurable[F 0] ξ) (hq : Measurable q)
    (_hqk : ∀ t : ℝ≥0, t ≤ 1 → ∀ y, Measurable[F t] (fun ω => q (ω,t,y)))
    (hqm : ∀ᵐ ω ∂P, Integrable (fun z => q (ω,z)) (box 1 univ))
    (_hqs : ∀ᵐ ω ∂P, MemLp (fun z => q (ω,z)) 2 (box 1 univ))
    (hqp : ∀ᵐ ω ∂P, ∀ᵐ z ∂box 1 univ, 0 ≤ q (ω,z))
    (ht : ∀ i, IsStoppingTime F (τ i))
    (_hη : ∀ i, Measurable[(ht i).measurableSpace] (η i))
    (p : PredictableField F H)
    (hf : ∀ᵐ ω ∂P, MemLp (fun z : ℝ≥0 × ℝ => H z.1 ω z.2) 2 (box 1 univ))
    (j : Tail.Jump d D (drive (view c) H) 0 1 (active U k) Z)
    (u : ∀ᵐ ω ∂P, ∀ᵐ y ∂Clock.spaceTime 1, view H ω y =
        beforeFlow (ξ ω) (fun z => q (ω,z)) (fun i => τ i ω) (fun i => η i ω) y +
        (Z 1 ω - drift a U k.hi (view c) H ω : Conv.Space) y) :
    Positive P (view H) := by
  obtain ⟨R,hR,hs'⟩ := support P hu hs
  have pb : Tail.Pred F (readField (view c)) := by rw [read_view]; exact pc
  have hb : ∀ (s : ℝ≥0) ω y, y ∉ U → view c ω (s,y) = 0 := by
    intro s ω y hy
    simp [view,Couple.Lip.slice,hs _ _ _ hy]
  let W := fun ω => emitted (ξ ω) (fun z => q (ω,z)) (fun i => τ i ω) (fun i => η i ω)
  have hm (ω : Ω) : Measurable (fun z => q (ω,z)) :=
    hq.comp (measurable_const.prodMk measurable_id)
  exact physical_positive (W := W)
    (G := fun ω => beforeFlow (ξ ω) (fun z => q (ω,z)) (fun i => τ i ω) (fun i => η i ω))
    hB hR (coefficient P pc hc) hs' pb hb p hf
    ((hqm.and hqp).mono fun ω h => emitted_input _ (hm ω) h.1 h.2 _ _)
    (hqm.mono fun ω h => emitted_eq _ (hm ω) h _ _) j u

end Unified.Local20.Cap
