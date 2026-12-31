import Actual.AttachLimit
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] (D : MarkedPRM δ P F)
   (μ : FiniteMeasure ℝ) {j : ℕ → ℕ} (hp : ∀ n, 0 < j n)
   (hj : Tendsto j atTop atTop) (b : Scheme δ.val) (hg : 1/δ.val ≤ γ) (hg' : γ < 1)
local notation "Sₙ" => (fun n => pairAt D (truncated δ (hp n)) μ b (hp n) (stable_range δ hg hg'))

include hj in
theorem stable_above (hk : ∀ n, 2 ≤ j n) :
    ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × State)) (_ : IsProbabilityMeasure Q)
      (B : MarkedPRM δ (extended Q) (joined Q F)), StrictMono φ ∧
      Q.map Prod.fst = P ∧ Relative P (Sₙ ∘ φ) Q ∧
      B.N = D.N ∘ outcome Q ∧ (∀ A, B.count A = D.count A ∘ outcome Q) ∧
      TendstoInDistribution (Sₙ ∘ φ) atTop
        (fun z => ((added Q z).1,stable B z)) (fun _ => P) (extended Q) := by
  let h : Admissible δ.val γ := ⟨δ.property.1,δ.property.2.le,hg,hg'⟩
  let L := fun n => truncated δ (hp n)
  have hm : ∀ n, Measurable (Sₙ n) := pair_meas (fun _ => D) L μ b hp h
  have ht : TightRV (fun _ => P) Sₙ :=
    joint_tight (fun _ => D) L μ b hp h hk (BridgeScale.C_lt_top δ).ne (fun n => truncated_scale δ (hp n))
  obtain ⟨φ,Q,hQ,hφ,hq,hr,law,he⟩ :=
    attach_limit hm (stable_meas D) ht (stable_coordinate hp hj D)
  have hx (t n) : Measurable[F t] (before t ∘ Sₙ (φ n)) :=
    past_meas D (L (φ n)) μ b (hp (φ n)) h t
  let B := marked_extension D hq hr hx
  refine ⟨φ,Q,hQ,B,hφ,hq,hr,rfl,fun _ => rfl,
    law.congr (fun _ => EventuallyEq.rfl) ?_⟩
  filter_upwards [he,stable_pull D B (preserves hq) rfl hp hj] with z hz hb
  exact Prod.ext rfl (hz.trans hb.symm)

include hj in
theorem stable_joint :
    ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × State)) (_ : IsProbabilityMeasure Q)
      (B : MarkedPRM δ (extended Q) (joined Q F)), StrictMono φ ∧
      Q.map Prod.fst = P ∧ Relative P (Sₙ ∘ φ) Q ∧
      B.N = D.N ∘ outcome Q ∧ (∀ A, B.count A = D.count A ∘ outcome Q) ∧
      TendstoInDistribution (Sₙ ∘ φ) atTop
        (fun z => ((added Q z).1,stable B z)) (fun _ => P) (extended Q) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hj.eventually (eventually_ge_atTop 2))
  let u := fun n => N+n
  have hu : StrictMono u := fun _ _ h => Nat.add_lt_add_left h N
  obtain ⟨φ,Q,hQ,B,hφ,H⟩ := stable_above D μ (j:=j ∘ u) (fun n => hp (u n))
    (hj.comp hu.tendsto_atTop) b hg hg' (fun n => hN _ (Nat.le_add_right _ _))
  exact ⟨u ∘ φ,Q,hQ,B,hu.comp hφ,H⟩

end SHEClosed.Actual.Tight
