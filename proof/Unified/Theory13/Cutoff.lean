import Unified.Theory13.Stopped
import Unified.Theory13.Points
import Unified.Theory13.Escape
import Unified.Theory13.Predictable

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Theory13

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {dt : Measure ℝ≥0} [IsFiniteMeasure dt] [NullSingletonClass dt]
  {κ : Measure ℝ} {ε : ℝ} {D : Finset ℤ} {l α R b : ℝ} {e f : ℤ → ℝ}
  {N : ℤ → Ω → Measure Point} {u x : ℝ≥0 × Ω → ℤ → ℝ}
  {V : Ω → ℤ → ℝ} {τ : Ω → WithTop ℝ≥0}

def live (τ : Ω → WithTop ℝ≥0) (u : ℝ≥0 × Ω → ℤ → ℝ) (p : ℝ≥0 × Ω) :=
  if 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2 then u p else 0

omit mΩ in
theorem crossing {ω : Ω} {p : Point} {i : ℤ}
    (ht : 0 < p.1) (hs : (p.1 : WithTop ℝ≥0) = τ ω)
    (ha : 0 < p.2.2) (hh : p.2.2 ≤ l * e i * (u (p.1,ω) i) ^ α)
    (hc : 1 ≤ N i ω {p}) :
    ENNReal.ofReal p.2.1 ≤ raw (N i) (accepted (rate l α e (live τ u) i)) ω := by
  apply atom_lower ha _ hc
  simpa [rate, live, ht, hs] using hh

def times (D : Finset ℤ) (N : ℤ → Ω → Measure Point) (B : ℝ) (ω : Ω) : Set ℝ≥0 :=
  ⋃ i ∈ (D : Set ℤ), Prod.fst '' {p ∈ box B | 1 ≤ N i ω {p}}

omit [NullSingletonClass dt] in
theorem finite_times (hε : 0 < ε)
    (hk : Integrable (fun z => z) (κ.restrict (Ici ε)))
    (hN : ∀ i ∈ D, HasCompensator P F dt (κ.restrict (Ici ε)) (N i)) (B : ℝ) :
    ∀ᵐ ω ∂P, (times D N B ω).Finite := by
  have h (i : D) := finite_candidates hε hk (hN i i.property) B
  filter_upwards [ae_all_iff.mpr h] with ω hw
  exact D.finite_toSet.biUnion fun i hi => (hw ⟨i,hi⟩).image Prod.fst

/-- The current and left states can differ only at an accepted point.
No equality of their values at the crossing is required. -/
def ChangesAt (D : Finset ℤ) (N : ℤ → Ω → Measure Point) (l α : ℝ) (e : ℤ → ℝ)
    (w x : ℝ≥0 × Ω → ℤ → ℝ) (ω : Ω) : Prop :=
  ∀ s, x (s,ω) ≠ w (s,ω) → ∃ i ∈ D, ∃ p : Point,
    p.1 = s ∧ 1 ≤ N i ω {p} ∧ 0 < p.2.2 ∧ p.2.2 ≤ rate l α e w i (s,ω)

omit mΩ [IsFiniteMeasure dt] in
theorem same_in_time (hl : 0 < l) (ha : 1 < α)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    (hp : ∀ p, ∀ i ∈ D, 0 ≤ u p i) (hb : ∀ p, mass D l (u p) ≤ R)
    {ω : Ω} (hc : ChangesAt D N l α e u x ω)
    (hf : (times D N (l * (R / l) ^ α) ω).Finite) :
    ∀ᵐ s ∂dt, x (s,ω) = u (s,ω) := by
  rw [ae_iff]
  refine measure_mono_null ?_ (hf.countable.measure_zero dt)
  intro s hs
  obtain ⟨i,hi,p,hsp,hc',hpos,hu⟩ := hc s hs
  unfold times
  refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, p, ?_, hsp⟩⟩
  exact ⟨⟨hpos, hu.trans (threshold hl ha (hp (s,ω)) (hb (s,ω)) hi (he i hi)).2⟩, hc'⟩

def Equation (D : Finset ℤ) (l α b : ℝ) (e f : ℤ → ℝ)
    (dt : Measure ℝ≥0) (N : ℤ → Ω → Measure Point)
    (w x : ℝ≥0 × Ω → ℤ → ℝ) (V : Ω → ℤ → ℝ) (ω : Ω) : Prop :=
  ∀ i ∈ D, V ω i = f i +
    (∫ s, heat D l (x (s,ω)) i - b * e i * (x (s,ω) i) ^ α ∂dt) +
      jump N (rate l α e w) i ω / l

omit [NullSingletonClass dt] in
theorem split_drift (hl : 0 < l) (ha : 1 < α)
    (hw : ∀ i ∈ D, Measurable[F.predictable] (fun p => u p i))
    (hp : ∀ p, ∀ i ∈ D, 0 ≤ u p i) (hb : ∀ p, mass D l (u p) ≤ R)
    {ω : Ω} (heq : Equation D l α b e f dt N u x V ω)
    (hs : ∀ᵐ s ∂dt, x (s,ω) = u (s,ω)) :
    Dynamics D l α b e f dt N u V ω := by
  intro i hi
  have hm : Measurable (fun p => u p i) :=
    (hw i hi).mono (SheTheorem.predictable_le_ambient F) le_rfl
  have hi' : Integrable (fun s => (u (s,ω) i) ^ α) dt := by
    refine (integrable_const (μ := dt) ((R / l) ^ α)).mono'
      ((hm.comp measurable_prodMk_right).pow_const α).aestronglyMeasurable ?_
    refine ae_of_all _ fun s => ?_
    have hn := hp (s,ω) i hi
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
    exact Real.rpow_le_rpow hn (coordinate hl (hp _) (hb _) hi) (by linarith)
  have h : (∫ s, heat D l (x (s,ω)) i - b * e i * (x (s,ω) i) ^ α ∂dt) =
      ∫ s, heat D l (u (s,ω)) i - b * e i * (u (s,ω) i) ^ α ∂dt :=
    integral_congr_ae (hs.mono fun s h => congrArg (fun y => heat D l y i - b * e i * (y i) ^ α) h)
  rw [heq i hi, h, integral_sub (heat_integrable hl hw hp hb ω i hi)
    (hi'.const_mul (b * e i)), ← add_sub_assoc]

omit mΩ in
/-- Left states are bounded even at the first hitting time. There is no
bound on the post-jump mass in this argument. -/
theorem before_bound (hR : 0 ≤ R)
    (hpre : ∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < τ ω →
      (∀ i ∈ D, 0 ≤ x (s,ω) i) ∧ mass D l (x (s,ω)) < R)
    (hleft : ∀ ω (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ τ ω → ∀ i ∈ D,
      Tendsto (fun r => x (r,ω) i) (𝓝[<] s) (𝓝 (u (s,ω) i))) (p : ℝ≥0 × Ω) :
    (∀ i ∈ D, 0 ≤ live τ u p i) ∧ mass D l (live τ u p) ≤ R := by
  rcases p with ⟨s,ω⟩
  by_cases hs : 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω
  · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩
    have ht := hleft ω s hs.1 hs.2
    have he : ∀ᶠ r in 𝓝[<] s, (↑(r : ℝ≥0) : WithTop ℝ≥0) < τ ω := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr) hs.2
    rw [show live τ u (s,ω) = u (s,ω) from ite_eq_left hs]
    constructor
    · intro i hi
      exact ge_of_tendsto (ht i hi) (he.mono fun r hr => (hpre ω r hr).1 i hi)
    · have hsum : Tendsto (fun r => mass D l (x (r,ω))) (𝓝[<] s)
          (𝓝 (mass D l (u (s,ω)))) :=
        (tendsto_finsetSum D (f := fun i r => x (r,ω) i) ht).const_mul l
      exact le_of_tendsto hsum (he.mono fun r hr => (hpre ω r hr).2.le)
  · rw [show live τ u (s,ω) = 0 from ite_eq_right hs]
    simp [mass, hR]

/-- Nonnegative stopped chain, with the actual cutoff and post-jump state.
The imposed stochastic input is the compensator on all predictable tests.
The drift equation uses current values, the acceptance test left values. -/
theorem cutoff_mean (hl : 0 < l) (ha : 1 < α) (hε : 0 < ε)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    (hk : Integrable (fun z => z) (κ.restrict (Ici ε)))
    (hm : b = ∫ z in Ici ε, z ∂κ)
    (hN : ∀ i ∈ D, HasCompensator P F dt (κ.restrict (Ici ε)) (N i))
    (ht : IsStoppingTime F τ)
    (hx : ∀ (s : ℝ≥0), ∀ i ∈ D, Measurable[F s] (fun ω => x (s,ω) i))
    (hR : 0 ≤ R)
    (hpre : ∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < τ ω →
      (∀ i ∈ D, 0 ≤ x (s,ω) i) ∧ mass D l (x (s,ω)) < R)
    (hleft : ∀ ω (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ τ ω → ∀ i ∈ D,
      Tendsto (fun r => x (r,ω) i) (𝓝[<] s) (𝓝 (u (s,ω) i)))
    (hc : ∀ᵐ ω ∂P, ChangesAt D N l α e (live τ u) (live τ x) ω)
    (hd : ∀ᵐ ω ∂P, Equation D l α b e f dt N (live τ u) (live τ x) V ω)
    (hv : AEStronglyMeasurable (fun ω => mass D l (V ω)) P)
    (hn : ∀ᵐ ω ∂P, ∀ i ∈ D, 0 ≤ V ω i) :
    Integrable (fun ω => mass D l (V ω)) P ∧
      (∫ ω, mass D l (V ω) ∂P) ≤ mass D l f := by
  have hp p := (before_bound hR hpre hleft p).1
  have hb p := (before_bound hR hpre hleft p).2
  have hw (i) (hi : i ∈ D) : Measurable[F.predictable] (fun p => live τ u p i) := by
    simp only [live, ite_apply, Pi.zero_apply]
    exact stopped_left (x := fun p => x p i) (u := fun p => u p i) ht
      (fun s => hx s i hi) (fun ω s hs hτ => hleft ω s hs hτ i hi)
  have hz : ∀ᵐ z ∂κ.restrict (Ici ε), 0 ≤ z :=
    (ae_restrict_mem measurableSet_Ici).mono fun _ h => hε.le.trans h
  refine stopped_mean hl ha he hN hk hz hm hw hp hb ?_ hv hn
  filter_upwards [hc, hd, finite_times hε hk hN (l * (R / l) ^ α)] with ω hc' hd' hf
  exact split_drift hl ha hw hp hb hd' (same_in_time hl ha he hp hb hc' hf)

#print axioms crossing
#print axioms finite_times
#print axioms cutoff_mean
end Unified.Theory13
