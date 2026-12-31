import Unified.Theory13.Cutoff

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory13

/-- Ordinary Lebesgue time on the nonnegative horizon (0,T]. -/
def clock (T : ℝ≥0) : Measure ℝ≥0 :=
  (volume.restrict (Ioc 0 (T : ℝ))).map Real.toNNReal

instance (T : ℝ≥0) : IsFiniteMeasure (clock T) :=
  Measure.isFiniteMeasure_map _ _

instance (T : ℝ≥0) : NullSingletonClass (clock T) where
  measure_singleton t := by
    unfold clock
    rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton _),
      Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton _))]
    refine measure_mono_null ?_ (measure_singleton (μ := (volume : Measure ℝ)) (t : ℝ))
    intro s hs
    change s = (t : ℝ)
    have h : s.toNNReal = t := hs.1
    exact (Real.coe_toNNReal s hs.2.1.le).symm.trans (congrArg NNReal.toReal h)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {κ : Measure ℝ} {ε : ℝ}
  {D : Finset ℤ} {l α : ℝ} {e f : ℤ → ℝ} {N : ℤ → Ω → Measure Point}

/-- Data for compatible stopped interlacings, all using the same Poisson inputs.
No mass estimate in expectation and no conclusion about explosion are fields. -/
structure Stops (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (D : Finset ℤ) (l α ε : ℝ) (κ : Measure ℝ) (e f : ℤ → ℝ)
    (N : ℤ → Ω → Measure Point) where
  R : ℕ → ℝ
  above : ∀ n, mass D l f < R n
  cofinal : ∀ b : ℝ, ∃ n, b < R n
  τ : ℕ → Ω → WithTop ℝ≥0
  stop : ∀ n, IsStoppingTime F (τ n)
  x : ℕ → ℝ≥0 × Ω → ℤ → ℝ
  u : ℕ → ℝ≥0 × Ω → ℤ → ℝ
  adapted : ∀ n (s : ℝ≥0), ∀ i ∈ D, Measurable[F s] (fun ω => x n (s,ω) i)
  before : ∀ n ω (s : ℝ≥0), (s : WithTop ℝ≥0) < τ n ω →
    (∀ i ∈ D, 0 ≤ x n (s,ω) i) ∧ mass D l (x n (s,ω)) < R n
  left : ∀ n ω (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ τ n ω → ∀ i ∈ D,
    Tendsto (fun r => x n (r,ω) i) (𝓝[<] s) (𝓝 (u n (s,ω) i))
  changes : ∀ n, ∀ᵐ ω ∂P, ChangesAt D N l α e (live (τ n) (u n)) (live (τ n) (x n)) ω
  equation : ∀ n, ∀ᵐ ω ∂P,
    Equation D l α (∫ z in Ici ε, z ∂κ) e f (clock T) N
      (live (τ n) (u n)) (live (τ n) (x n)) (fun a => x n (T,a)) ω
  terminal : ∀ n, Measurable (fun ω => mass D l (x n (T,ω)))
  positive : ∀ n ω, ∀ i ∈ D, 0 ≤ x n (T,ω) i
  hit : ∀ n ω, τ n ω ≤ (T : WithTop ℝ≥0) → R n ≤ mass D l (x n (T,ω))
  consistent : ∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < τ n ω → ∀ k ≥ n, x k (T,ω) = x n (T,ω)

/-- Actual accepted atoms at all sites, including the crossing time.
Distinct marks at a common time are retained. -/
def arrivals (D : Finset ℤ) (N : ℤ → Ω → Measure Point)
    (q : ℤ → ℝ≥0 × Ω → ℝ) (ω : Ω) : Set (ℤ × Point) :=
  {a | a.1 ∈ D ∧ 1 ≤ N a.1 ω {a.2} ∧ 0 < a.2.2.2 ∧ a.2.2.2 ≤ q a.1 (a.2.1,ω)}

theorem finite_arrivals (hl : 0 < l) (ha : 1 < α) (hε : 0 < ε)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    (hk : Integrable (fun z => z) (κ.restrict (Ici ε)))
    (hN : ∀ i ∈ D, HasCompensator P F (clock T) (κ.restrict (Ici ε)) (N i))
    (C : Stops P F T D l α ε κ e f N) (n : ℕ) (hR : 0 ≤ C.R n) :
    ∀ᵐ ω ∂P, (arrivals D N (rate l α e (live (C.τ n) (C.u n))) ω).Finite := by
  let B := l * (C.R n / l) ^ α
  have h (i : D) := finite_candidates hε hk (hN i i.property) B
  filter_upwards [ae_all_iff.mpr h] with ω hw
  let A (i : ℤ) := Prod.mk i '' {p ∈ box B | 1 ≤ N i ω {p}}
  have hA : (⋃ i ∈ (D : Set ℤ), A i).Finite :=
    D.finite_toSet.biUnion fun i hi => (hw ⟨i,hi⟩).image (Prod.mk i)
  refine hA.subset ?_
  rintro ⟨i,p⟩ ⟨hi,hat,hpos,hq⟩
  obtain ⟨hp,hb⟩ := before_bound hR (C.before n) (C.left n) (p.1,ω)
  have hB : p.2.2 ≤ B := hq.trans (threshold hl ha hp hb hi (he i hi)).2
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, p, ⟨⟨hpos,hB⟩,hat⟩, rfl⟩⟩

/-- The explosion event here is reaching every level before T.
On a path missing a level, all accepted times lie in a finite set. -/
theorem localize (hl : 0 < l) (ha : 1 < α) (hε : 0 < ε)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (hf : ∀ i ∈ D, 0 ≤ f i)
    (hk : Integrable (fun z => z) (κ.restrict (Ici ε)))
    (hN : ∀ i ∈ D, HasCompensator P F (clock T) (κ.restrict (Ici ε)) (N i))
    (C : Stops P F T D l α ε κ e f N) :
    (∀ n, P.real {ω | C.τ n ω ≤ (T : WithTop ℝ≥0)} ≤ mass D l f / C.R n) ∧
    P (⋂ n, {ω | C.τ n ω ≤ (T : WithTop ℝ≥0)}) = 0 ∧
    ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, 0 ≤ X ω) ∧ Integrable X P ∧
      (∫ ω, X ω ∂P) ≤ mass D l f ∧
      ∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ≥0) < C.τ n ω ∧
        X ω = mass D l (C.x n (T,ω)) ∧
        (arrivals D N (rate l α e (live (C.τ n) (C.u n))) ω).Finite := by
  let S (n : ℕ) (ω : Ω) := mass D l (C.x n (T,ω))
  let E (n : ℕ) := {ω | C.τ n ω ≤ (T : WithTop ℝ≥0)}
  have hR (n) : 0 < C.R n :=
    lt_of_le_of_lt (mul_nonneg hl.le (Finset.sum_nonneg hf)) (C.above n)
  have hp (n) (ω) : 0 ≤ S n ω := mul_nonneg hl.le (Finset.sum_nonneg (C.positive n ω))
  have hh (n) : E n ⊆ {ω | C.R n ≤ S n ω} := fun ω h => C.hit n ω h
  have hi (n) : Integrable (S n) P ∧ (∫ ω, S n ω ∂P) ≤ mass D l f :=
    cutoff_mean hl ha hε he hk rfl hN (C.stop n) (C.adapted n) (hR n).le
      (C.before n) (C.left n) (C.changes n) (C.equation n)
      (C.terminal n).aestronglyMeasurable (ae_of_all _ (C.positive n))
  refine ⟨fun n => exit_bound (hR n) (hh n) (ae_of_all _ (hp n)) (hi n).1 (hi n).2,
    no_escape hR C.cofinal hh (fun n => ae_of_all _ (hp n)) hi, ?_⟩
  have hc : ∀ᵐ ω ∂P, ∀ n, ω ∉ E n → ∀ k ≥ n, S k ω = S n ω := by
    filter_upwards [C.consistent] with ω hw n hn k hk
    exact congrArg (mass D l) (hw n (lt_of_not_ge hn) k hk)
  obtain ⟨X,hX,hpX,hiX,hbX,hv⟩ := unstop hR C.cofinal hh hp C.terminal hi hc
  refine ⟨X,hX,hpX,hiX,hbX,?_⟩
  filter_upwards [hv, ae_all_iff.mpr (fun n => finite_arrivals hl ha hε he hk hN C n (hR n).le)]
    with ω hw ht
  obtain ⟨n, hn⟩ := hw.1
  exact ⟨n, lt_of_not_ge hn, hw.2 n hn, ht n⟩

#print axioms localize
end Unified.Theory13
