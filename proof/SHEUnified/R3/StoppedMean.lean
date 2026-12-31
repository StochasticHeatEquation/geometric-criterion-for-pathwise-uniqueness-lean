import SHEUnified.R3.Compensation

open MeasureTheory Set Filter Topology Unified.Theory13 Unified.Theory14
open scoped NNReal ENNReal

noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} [m : MeasurableSpace Ω]

/-- One stopped chain on a fixed horizon. The input x is already stopped,
so x(T) includes any crossing jump. The drift uses the current state and
only the jump threshold uses the left state. No bound after the jump. -/
structure StoppedChain (L : Dual.Model D) (T : ℝ≥0) (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (N : ℤ → Ω → Measure Dual.Raw) (f : ℤ → ℝ)
    (R : ℝ) (τ : Ω → WithTop ℝ≥0) (x u : ℝ≥0 × Ω → ℤ → ℝ) : Prop where
  initial : ∀ i ∈ D, 0 ≤ f i
  above : mass D L.l f < R
  stop : IsStoppingTime F τ
  adapted : ∀ s : ℝ≥0, ∀ i ∈ D, Measurable[F s] (fun ω => x (s,ω) i)
  before : ∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < τ ω →
    (∀ i ∈ D, 0 ≤ x (s,ω) i) ∧ mass D L.l (x (s,ω)) < R
  left : ∀ ω (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ τ ω → ∀ i ∈ D,
    Tendsto (fun r => x (r,ω) i) (𝓝[<] s) (𝓝 (u (s,ω) i))
  changes : ∀ᵐ ω ∂P, ChangesAt D N L.l L.α L.e (live τ u) (live τ x) ω
  equation : ∀ᵐ ω ∂P, Equation D L.l L.α (∫ z in Ici L.ε, z ∂L.κ) L.e f
    (clock T) N (live τ u) (live τ x) (fun a => x (T,a)) ω
  positive : ∀ᵐ ω ∂P, ∀ i ∈ D, 0 ≤ x (T,ω) i

variable {L : Dual.Model D} {T : ℝ≥0} {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {N : ℤ → Ω → Measure Dual.Raw} {f : ℤ → ℝ} {R : ℝ}
    {τ : Ω → WithTop ℝ≥0} {x u : ℝ≥0 × Ω → ℤ → ℝ}

/-- Full-axis compensation can be used without changing the paper's
positive-axis dynamics, even at the atom that triggers the stop. -/
theorem full_axis_chain
    (C : StoppedChain L T P F (Dual.positive N) f R τ x u) :
    StoppedChain L T P F N f R τ x u := by
  refine ⟨C.initial,C.above,C.stop,C.adapted,C.before,C.left,?_,?_,C.positive⟩
  · filter_upwards [C.changes] with ω h
    intro s hs
    obtain ⟨i,hi,p,hp,hm,ha,hb⟩ := h s hs
    rw [Dual.positive_atom N i ω ha] at hm
    exact ⟨i,hi,p,hp,hm,ha,hb⟩
  · filter_upwards [C.equation] with ω h
    intro i hi
    have he : jump (Dual.positive N) (rate L.l L.α L.e (live τ u)) i ω =
        jump N (rate L.l L.α L.e (live τ u)) i ω :=
      congrArg ENNReal.toReal (Source.same_jump N i ω (rate L.l L.α L.e (live τ u) i))
    rw [← he]
    exact h i hi

variable [IsProbabilityMeasure P]

theorem stopped_mass_mean
    (hN : ∀ i ∈ D, HasCompensator P F (clock T) (L.κ.restrict (Ici L.ε)) (N i))
    (C : StoppedChain L T P F N f R τ x u) :
    Integrable (fun ω => mass D L.l (x (T,ω))) P ∧
      (∫ ω, mass D L.l (x (T,ω)) ∂P) ≤ mass D L.l f := by
  have hR : 0 ≤ R :=
    le_trans (mul_nonneg L.hl.le (Finset.sum_nonneg C.initial)) C.above.le
  have hv : Measurable (fun ω => mass D L.l (x (T,ω))) := by
    unfold mass
    exact measurable_const.mul (Finset.measurable_fun_sum D fun i hi =>
      (C.adapted T i hi).mono (F.le T) le_rfl)
  exact cutoff_mean L.hl L.hα L.hε L.binary L.moment rfl hN C.stop C.adapted
    hR C.before C.left C.changes C.equation hv.aestronglyMeasurable C.positive

/-- Real-valued jump/absorption cancellation for the actual stopped rate.
In particular q is predictable and bounded without new hypotheses. -/
theorem stopped_site_mean
    (hN : ∀ i ∈ D, HasCompensator P F (clock T) (L.κ.restrict (Ici L.ε)) (N i))
    (C : StoppedChain L T P F N f R τ x u) {i : ℤ} (hi : i ∈ D) :
    let q := rate L.l L.α L.e (live τ u) i
    let b := ∫ z in Ici L.ε, z ∂L.κ
    (∀ᵐ ω ∂P, raw (N i) (accepted q) ω < ∞) ∧
    Integrable (fun ω => (raw (N i) (accepted q) ω).toReal) P ∧
    Integrable (loss (clock T) b q) P ∧
    (∫ ω, (raw (N i) (accepted q) ω).toReal ∂P) = ∫ ω, loss (clock T) b q ω ∂P := by
  have hR : 0 ≤ R :=
    le_trans (mul_nonneg L.hl.le (Finset.sum_nonneg C.initial)) C.above.le
  have hw : Measurable[F.predictable] (fun p => live τ u p i) := by
    simp only [live, ite_apply, Pi.zero_apply]
    exact stopped_left (x := fun p => x p i) (u := fun p => u p i) C.stop
      (fun s => C.adapted s i hi) (fun ω s hs hτ => C.left ω s hs hτ i hi)
  have hq : Measurable[F.predictable] (rate L.l L.α L.e (live τ u) i) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurable_const.mul (hw.pow_const L.α)
  apply compensate_site L T (B := L.l * (R / L.l) ^ L.α) (hN i hi) hq
  intro p
  obtain ⟨hp,hm⟩ := before_bound hR C.before C.left p
  exact threshold L.hl L.hα hp hm hi (L.binary i hi)



section
variable {τ₀ : Source.Space D → WithTop ℝ≥0}
    {x₀ u₀ : ℝ≥0 × Source.Space D → ℤ → ℝ}

/-- The stopped chain sees only the positive part of each site driver. -/
theorem source_stopped_mean (L : Dual.Model D) (T : ℝ≥0)
    (C : StoppedChain L T (Source.law D (Dual.fullIntensity L T)) (Source.history D)
      (Dual.positive (Source.noise D)) f R τ₀ x₀ u₀) :
    Integrable (fun ω => mass D L.l (x₀ (T,ω))) (Source.law D (Dual.fullIntensity L T)) ∧
    (∫ ω, mass D L.l (x₀ (T,ω)) ∂Source.law D (Dual.fullIntensity L T)) ≤ mass D L.l f :=
  stopped_mass_mean (source_compensator L T) (full_axis_chain C)

end

theorem lift_stopped_mean (L : Dual.Model D) (T : ℝ≥0)
    [P.IsComplete] {Y : Ω → Source.Space D}
    (hy : MeasurePreserving Y P (Source.law D (Dual.fullIntensity L T)))
    (C : StoppedChain L T P (Source.Lift.usual P (Source.Lift.recorded hy.measurable))
      (Dual.positive (Source.Lift.driver Y)) f R τ x u) :
    Integrable (fun ω => mass D L.l (x (T,ω))) P ∧
      (∫ ω, mass D L.l (x (T,ω)) ∂P) ≤ mass D L.l f :=
  stopped_mass_mean (lift_compensator L T hy) (full_axis_chain C)

/-- The exact stopped-mass input on any one layer of the compatible
family used for nonexplosion. Neither cofinality nor a post-jump bound
is needed for this layer. -/
theorem layer_mean (L : Dual.Model D) (T : ℝ≥0)
    (hf : ∀ i ∈ D, 0 ≤ f i)
    (C : Stops (Source.law D (Dual.fullIntensity L T)) (Source.history D) T
      D L.l L.α L.ε L.κ L.e f (Source.noise D)) (n : ℕ) :
    Integrable (fun ω => mass D L.l (C.x n (T,ω))) (Source.law D (Dual.fullIntensity L T)) ∧
    (∫ ω, mass D L.l (C.x n (T,ω)) ∂Source.law D (Dual.fullIntensity L T)) ≤ mass D L.l f := by
  have chain : StoppedChain L T (Source.law D (Dual.fullIntensity L T)) (Source.history D)
      (Source.noise D) f (C.R n) (C.τ n) (C.x n) (C.u n) :=
    ⟨hf,C.above n,C.stop n,C.adapted n,C.before n,C.left n,C.changes n,C.equation n,
      ae_of_all _ (C.positive n)⟩
  exact stopped_mass_mean (source_compensator L T) chain

end SHEUnified.R3
