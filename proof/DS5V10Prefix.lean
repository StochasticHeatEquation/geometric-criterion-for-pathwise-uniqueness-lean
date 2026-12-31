import DS5V10Window

/-! L22 OB28LocalPrefix on the same-driver SchemeCase. Apply L28 v9
    first with arbitrarily small failure and then at the uniform threshold. -/
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Unified.Local16 Unified.Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.DC30
open scoped NNReal ENNReal
namespace DS5.V10
set_option maxHeartbeats 3000000
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

open Unified.Local16.BiasPrefixScope
theorem SchemeCase.physical_at_small_mass
    (a : BiasedShift.Range α γ) (hC : 0 ≤ C) (p : ℝ) (hp : 0 < p)
    (z : SchemeCase P F α γ (growthHeightExponent α γ) c C J)
    (hm : z.d < 1) :
    ∀ e : ℝ, 0 < e → ∃ R : ℝ,
      (schemeLaw z).real (PhysicalGood z.X z.Y J (growthHeightExponent α γ)
        (growthMassExponent α γ) p R)ᶜ ≤ e := by
  intro e he
  obtain ⟨R,_,hr⟩ := DotBias6.physical_on_window a hp he hC hC
  obtain ⟨Z,hb,hf,hx,hy⟩ := z.same_driver a.g1 a.g2
  letI : IsProbabilityMeasure z.π := z.πprob
  exact ⟨R,hr (Z := Z) (pi0 := z.π) (J := J) z.hξ z.interval hb hf z.pos hm
    z.starts z.fourth z.heat hx hy z.ordered⟩

theorem SchemeCase.finite_domain
    (a : BiasedShift.Range α γ) (hC : 0 ≤ C)
    (z : SchemeCase P F α γ (growthHeightExponent α γ) c C J)
    (hm : z.d < 1) :
    ∀ᵐ w ∂schemeLaw z, ∀ i ≤ J, normalized z.X z.Y (meshTime J i) squareCost w ≠ ∞ := by
  letI : IsProbabilityMeasure (schemeLaw z) := (z.likelihood a.g1 a.g2).prob
  refine guard_of_every_cost fun e he => ?_
  obtain ⟨R,hR⟩ := z.physical_at_small_mass a hC 1 one_pos hm e he
  exact ⟨_,hR,fun w hw => hw.2.2⟩

theorem windowPrefix (a : BiasedShift.Range α γ) (hC : 0 ≤ C)
    (p e : ℝ) (hp : 0 < p) (he : 0 < e) :
    ∃ R : ℝ, 0 ≤ R ∧ smallWindow.{v} α γ (growthHeightExponent α γ) c C
      (fun z => schemePrefix p R e z) := by
  obtain ⟨J₀,R,hR,hb⟩ := DotBias6.bias_prefix_on_window.{v} a hp he hC hC hC
  obtain ⟨J₁,hs⟩ := small_mass_eventual hC (growthMassExponent_pos a.a1 a.a2 a.g2)
  refine ⟨R,hR,allRegularizations _ (max J₀ J₁) ?_⟩
  intro Ω m P iP F fc fr J hj z
  obtain ⟨Z,hA,hf,hx,hy⟩ := z.same_driver a.g1 a.g2
  letI : IsProbabilityMeasure z.π := z.πprob
  letI : IsProbabilityMeasure (schemeLaw z) := (z.likelihood a.g1 a.g2).prob
  have hm : z.d < 1 := z.between.2.trans_lt (hs J ((le_max_right ..).trans hj))
  refine ⟨?_,z.finite_domain a hC hm⟩
  rw [event_eq_prefix]
  have h := hb (Z := Z) (pi0 := z.π) (J := J) z.hξ z.interval hA hf
    ((le_max_left ..).trans hj) z.pos z.between.2 z.starts z.fourth z.heat hx hy z.ordered
  have hs : PhysicalGood z.X z.Y J (growthHeightExponent α γ) (growthMassExponent α γ) p R ⊆
      biasPrefixGood z.X z.Y J (growthHeightExponent α γ) (growthMassExponent α γ) p R :=
    fun _ hw => hw.1
  have hm := measure_mono (μ := schemeLaw z) (Set.compl_subset_compl.mpr hs)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hm).trans h

theorem windowGrowth {H ε : ℝ} (a : BiasedShift.Range α γ)
    (hc : 0 < c) (hlt : c < C) (hH : growthHeightExponent α γ + 1/2 < H)
    (he : 0 < ε)
    (hlog : ∀ G r D : ℝ, 0 < G → 0 < r → 0 < D →
      ∃ K B : ℝ, 1 ≤ K ∧ smallWindow.{v} α γ (growthHeightExponent α γ) c C
        (fun z => schemeGain G r D K B z)) :
    ∃ U : ℝ, 0 < U ∧ smallWindow.{v} α γ (growthHeightExponent α γ) c C
      (fun z => schemeOutput H ε U z) :=
  uniformOfBounds a.g1 a.g2 hc (growthMassExponent_pos a.a1 a.a2 a.g2).le
    hH he (windowPrefix a (hc.le.trans hlt.le)) hlog

#print axioms SchemeCase.physical_at_small_mass
#print axioms SchemeCase.finite_domain
#print axioms windowPrefix
#print axioms windowGrowth
end DS5.V10
