import OB28LocalEvent
import OB28DotBias6GrowthWindow

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}
open Unified.Local16.BiasPrefixScope
theorem OrderedCase.physical_at_small_mass
    (a : BiasedShift.Range α γ) (hC : 0 ≤ C) (p : ℝ) (hp : 0 < p)
    (z : OrderedCase P F α γ (growthHeightExponent α γ) c C J)
    (hm : z.d < 1) :
    ∀ e : ℝ, 0 < e → ∃ R : ℝ,
      (tilted z).real (PhysicalGood z.X z.Y J (growthHeightExponent α γ)
        (growthMassExponent α γ) p R)ᶜ ≤ e := by
  intro e he
  obtain ⟨R,_,hr⟩ := DotBias6.physical_on_window a hp he hC hC
  obtain ⟨Z,hb,hf,hx,hy⟩ := z.same_driver a.g1 a.g2
  letI : IsProbabilityMeasure z.π := z.πprob
  exact ⟨R,hr (Z := Z) (pi0 := z.π) (J := J) z.hξ z.interval hb hf z.pos hm
    z.starts z.fourth z.heat hx hy z.ordered⟩

theorem OrderedCase.finite_domain
    (a : BiasedShift.Range α γ) (hC : 0 ≤ C)
    (z : OrderedCase P F α γ (growthHeightExponent α γ) c C J)
    (hm : z.d < 1) :
    ∀ᵐ w ∂tilted z, ∀ i ≤ J, normalized z.X z.Y (meshTime J i) squareCost w ≠ ∞ := by
  letI : IsProbabilityMeasure (tilted z) := (z.likelihood a.g1 a.g2).prob
  refine guard_of_every_cost fun e he => ?_
  obtain ⟨R,hR⟩ := z.physical_at_small_mass a hC 1 one_pos hm e he
  exact ⟨_,hR,fun w hw => hw.2.2⟩

theorem prefix_actual (a : BiasedShift.Range α γ) (hC : 0 ≤ C)
    (p e : ℝ) (hp : 0 < p) (he : 0 < e) :
    ∃ R : ℝ, 0 ≤ R ∧ atSmall.{v} α γ (growthHeightExponent α γ) c C
      (fun z => prefixInputs p R e z) := by
  obtain ⟨J₀,R,hR,hb⟩ := DotBias6.bias_prefix_on_window.{v} a hp he hC hC hC
  obtain ⟨J₁,hs⟩ := small_mass_eventual hC (growthMassExponent_pos a.a1 a.a2 a.g2)
  refine ⟨R,hR,no_regularity_threshold _ (max J₀ J₁) ?_⟩
  intro Ω m P iP F fc fr J hj z
  obtain ⟨Z,hA,hf,hx,hy⟩ := z.same_driver a.g1 a.g2
  letI : IsProbabilityMeasure z.π := z.πprob
  letI : IsProbabilityMeasure (tilted z) := (z.likelihood a.g1 a.g2).prob
  have hm : z.d < 1 := z.between.2.trans_lt (hs J ((le_max_right ..).trans hj))
  refine ⟨?_,z.finite_domain a hC hm⟩
  rw [event_eq_prefix]
  have h := hb (Z := Z) (pi0 := z.π) (J := J) z.hξ z.interval hA hf
    ((le_max_left ..).trans hj) z.pos z.between.2 z.starts z.fourth z.heat hx hy z.ordered
  have hs : PhysicalGood z.X z.Y J (growthHeightExponent α γ) (growthMassExponent α γ) p R ⊆
      biasPrefixGood z.X z.Y J (growthHeightExponent α γ) (growthMassExponent α γ) p R :=
    fun _ hw => hw.1
  have hm := measure_mono (μ := tilted z) (Set.compl_subset_compl.mpr hs)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hm).trans h

theorem ordered_from_gain {H ε : ℝ} (a : BiasedShift.Range α γ)
    (hc : 0 < c) (hlt : c < C) (hH : growthHeightExponent α γ + 1/2 < H)
    (he : 0 < ε)
    (hlog : ∀ G r D : ℝ, 0 < G → 0 < r → 0 < D →
      ∃ K B : ℝ, 1 ≤ K ∧ atSmall.{v} α γ (growthHeightExponent α γ) c C
        (fun z => gainInputs G r D K B z)) :
    ∃ U : ℝ, 0 < U ∧ atSmall.{v} α γ (growthHeightExponent α γ) c C
      (fun z => growthOutput H ε U z) :=
  ordered_uniform a.g1 a.g2 hc (growthMassExponent_pos a.a1 a.a2 a.g2).le
    hH he (prefix_actual a (hc.le.trans hlt.le)) hlog

end SHEUnified.DC30
end
#check SHEUnified.DC30.OrderedCase.physical_at_small_mass
#print axioms SHEUnified.DC30.OrderedCase.physical_at_small_mass
#check SHEUnified.DC30.OrderedCase.finite_domain
#print axioms SHEUnified.DC30.OrderedCase.finite_domain
#check SHEUnified.DC30.prefix_actual
#print axioms SHEUnified.DC30.prefix_actual
#check SHEUnified.DC30.ordered_from_gain
#print axioms SHEUnified.DC30.ordered_from_gain
