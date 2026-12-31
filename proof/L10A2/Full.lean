import L10A2.L2Gain

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 SHEUnified.R2 Unified.Stable Unified.Couple.Lip
set_option maxHeartbeats 600000

variable {O P : Option (ℝ × ℝ)} {D E : Dom} {r L δ : ℝ} {T S : ℝ≥0}
    {b u v f g : Pt → ℝ} {φ : ℝ → ℝ} {M N : Measure Pt} {a : Index}

/-- No spatial restriction is needed to recover pathwise mass. -/
theorem gain_original [IsFiniteMeasure M] (hδ : 0 < δ) (hb : Measurable b) (hc : Range L b)
    (hm : Measurable u) (hu : MemLp u 2 (Clock.spaceTime T))
    (h : Original (physical O) M T a δ b u) :
    Integrable u (Clock.spaceTime T) := by
  have hr : tail a δ * L ≤ tail a δ * L := le_rfl
  obtain ⟨hr',hp,hb'⟩ := actual_bounds hδ hb hc hr
  have he := (physical_duhamel hδ hr hb hc hm hu).mp h
  change MemLp u 2 (strip T) at hu
  exact gain hr' hp hb' hm hu ((mild_testing hr' hp hm hu).mp he)

/-- Arbitrary nested physical heat domains, including the whole line.
The two input measures are not required to agree, to avoid atoms, or
to be supported in their respective windows. No compact support for b. -/
theorem comparison [IsFiniteMeasure M] [IsFiniteMeasure N]
    (hδ : 0 < δ) (hb : Measurable b) (hc : Range L b)
    (hOP : spatialDomain O ⊆ spatialDomain P) (hMN : M ≤ N)
    (hm : Measurable u) (hn : Measurable v)
    (hu : MemLp u 2 (Clock.spaceTime T)) (hv : MemLp v 2 (Clock.spaceTime T))
    (h : Original (physical O) M T a δ b u) (h' : Original (physical P) N T a δ b v) :
    (∀ᵐ p ∂Clock.spaceTime T, 0 ≤ u p ∧ u p ≤ v p) ∧
      ∀ S ≤ T, ∀ φ : ℝ → ℝ, BTest φ → (∀ y, 0 ≤ φ y) →
        0 ≤ read (physical O) M T S (potential a δ b) u φ ∧
        read (physical O) M T S (potential a δ b) u φ ≤
          read (physical P) N T S (potential a δ b) v φ := by
  have hr : tail a δ * L ≤ tail a δ * L := le_rfl
  obtain ⟨hr',hp,hb'⟩ := actual_bounds hδ hb hc hr
  have hi : Integrable u (strip T) := gain_original hδ hb hc hm hu h
  have hj : Integrable v (strip T) := gain_original hδ hb hc hn hv h'
  have he := (mild_weak le_rfl hp hm hi).mp (negative_iff.mp (original_iff.mp h))
  have he' := (mild_weak le_rfl hp hn hj).mp (negative_iff.mp (original_iff.mp h'))
  have hs := physical_single O T hr'
  have hs' := physical_single P T hr'
  have hDE : nested (physical O) (physical P) := by
    rw [nested,physical_domain,physical_domain]
    exact hOP
  have ho := ordered hr' hp hb' hDE hMN hm hn hi hj
    ((weak_iff hs hr' hp hi).mp he) ((weak_iff hs' hr' hp hj).mp he')
  exact ⟨ho,fun _ hS _ hf hnn =>
    read_order hs hs' hr' hp hb' hDE hMN hi hj he he' ho hS hf hnn⟩

theorem self_nonnegative [IsFiniteMeasure M] (hδ : 0 < δ) (hb : Measurable b)
    (hc : Range L b) (hm : Measurable u) (hu : MemLp u 2 (Clock.spaceTime T))
    (h : Original (physical O) M T a δ b u) :
    (∀ᵐ p ∂Clock.spaceTime T, 0 ≤ u p) ∧
      ∀ S ≤ T, ∀ φ : ℝ → ℝ, BTest φ → (∀ y, 0 ≤ φ y) →
        0 ≤ read (physical O) M T S (potential a δ b) u φ := by
  have he := comparison hδ hb hc Subset.rfl le_rfl hm hm hu hu h h
  exact ⟨he.1.mono fun _ h' => h'.1,fun S hS φ hf hn => (he.2 S hS φ hf hn).1⟩

/-- Negative potential and a single read on an actual prefix. -/
theorem read_prefix [IsFiniteMeasure M] (hδ : 0 < δ) (hr : tail a δ * L ≤ r)
    (hb : Measurable b) (hc : Range L b) (hm : Measurable u)
    (hu : MemLp u 2 (Clock.spaceTime T)) (h : Original (physical O) M T a δ b u)
    (hS : S ≤ T) (hf : BTest φ) :
    read (physical O) M T S (potential a δ b) u φ =
      observed (physical O) M T S r (potential a δ b) u φ + diagonal (physical O) M S φ := by
  obtain ⟨hr',hp,_⟩ := actual_bounds hδ hb hc hr
  have hi : Integrable u (strip T) := gain_original hδ hb hc hm hu h
  have he := (mild_weak le_rfl hp hm hi).mp (negative_iff.mp (original_iff.mp h))
  rw [read,observed_eq (physical_single O T hr') hr' hp hi he hS hf]

/-- Uniqueness in the original pathwise square-integrable class. -/
theorem original_unique [IsFiniteMeasure M] (hδ : 0 < δ) (hb : Measurable b)
    (hc : Range L b) (hm : Measurable u) (hn : Measurable v)
    (hu : MemLp u 2 (Clock.spaceTime T)) (hv : MemLp v 2 (Clock.spaceTime T))
    (h : Original (physical O) M T a δ b u) (h' : Original (physical O) M T a δ b v) :
    u =ᵐ[Clock.spaceTime T] v := by
  filter_upwards [(comparison hδ hb hc Subset.rfl le_rfl hm hn hu hv h h').1,
    (comparison hδ hb hc Subset.rfl le_rfl hn hm hv hu h' h).1] with _ h₁ h₂
  exact le_antisymm h₁.2 h₂.2

end Unified.Theory11.BandClosure.A2
end
