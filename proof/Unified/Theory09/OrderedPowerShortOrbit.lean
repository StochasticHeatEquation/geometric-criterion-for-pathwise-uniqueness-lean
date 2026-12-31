import Actual.OrderedExistence
import Unified.Local18.FocusVariation
import Unified.Local17.OrderedWeakKernel
import Unified.Theory15.UniformOrbit
import Unified.Local19.ActualShortSquares
import Unified.Theory09.ShortCombined

open MeasureTheory ProbabilityTheory Set SheTheorem
open Unified.Local17 Unified.Local17.Physical
open SHEClosed.Actual.Tight.Series (gaussian_ordered_power stable_ordered_power OrderedPaths)
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Theory09

universe v
variable {i : Option Stable.Index} {γ b : ℝ}

def twoStarts (ν δ : FM) : Bool → FM
  | false => ν
  | true => ν + δ

theorem twoStarts_order (ν δ : FM) :
    ((twoStarts ν δ false) : Measure ℝ) ≤ ((twoStarts ν δ true) : Measure ℝ) := by
  change (ν : Measure ℝ) ≤ (ν : Measure ℝ) + (δ : Measure ℝ)
  exact fun A => (show (ν : Measure ℝ) A ≤ (ν : Measure ℝ) A + (δ : Measure ℝ) A from le_self_add)

theorem ordered_pair_exists {ν δ : FM} {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Bool → Paths.Process Ω}
    (sol : ∀ j, orderedWeak i γ P F (twoStarts ν δ j) (X j))
    (ad : ∀ j, Adapted F (X j)) (ord : ∀ᵐ ω ∂P, OrderedPaths (twoStarts ν δ) X ω) :
    Nonempty (OrderedWeakPair.{0} i γ ν δ) := by
  by_cases h : ν = 0
  · exact ⟨{ Ω := Ω, m := m, P := P, F := F, X := X true, U := 0, Z := X true
             upper := sol true, lower := Or.inr ⟨h,rfl⟩, adapted := ad true
             split := ae_of_all _ fun _ _ => (zero_add _).symm }⟩
  let Z : Paths.Process Ω := fun t ω => variation (X true t ω) (X false t ω)
  have az : Adapted F Z := fun t =>
    @Local18.Focus.variationMeas Ω (F t) (X true t) (X false t) (ad true t) (ad false t)
  refine ⟨{ Ω := Ω, m := m, P := P, F := F, X := X true, U := X false, Z := Z
            upper := sol true, lower := Or.inl ⟨h,sol false⟩, adapted := az, split := ?_ }⟩
  filter_upwards [ord] with ω hw
  intro t
  symm
  rw [add_comm]
  apply Subtype.ext
  exact variation_add_of_order (hw false true (twoStarts_order ν δ) t)

theorem ordered_power_pair (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (ν δ : FM) :
    Nonempty (OrderedWeakPair.{0} i γ ν δ) := by
  cases i with
  | none =>
    obtain ⟨Ω,m,P,pr,F,ic,rc,W,X,u,h,ho⟩ :=
      gaussian_ordered_power (twoStarts ν δ) hg.1 hg.2
    exact ordered_pair_exists (P := P) (F := F) (X := X)
      (fun j => ⟨W,u j,(h j).1⟩) (fun j => (h j).2.1.adapted) ho
  | some a =>
    obtain ⟨Ω,m,P,pr,F,ic,rc,D,X,u,h,ho⟩ :=
      stable_ordered_power (twoStarts ν δ) a hg.1 hg.2
    exact ordered_pair_exists (P := P) (F := F) (X := X)
      (fun j => ⟨D,u j,(h j).1⟩) (fun j => (h j).2.1.adapted) ho

def ordered_power_weak_family (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) :
    OrderedWeakFamily.{0} i γ :=
  fun ν δ _ => Classical.choice (ordered_power_pair hg ν δ)

theorem ordered_kernel_universe (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) :
    orderedKernel.{0} i hg = orderedKernel.{v} i hg := by
  cases i with
  | none => exact Theory15.white_universe.{0,v} hg
  | some a => exact Theory15.jump_universe.{0,v} (b := a) hg

/-- The joint law lives on two copies of the finite-measure space even when
the selected transition kernel uses a larger sample universe. -/
theorem ordered_power_short_order (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    ShortOrder.{0} (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b := by
  rw [← ordered_kernel_universe.{v} hg]
  intro s hs μ ν le _
  obtain ⟨p,pr,hx,hu,ord⟩ := ordered_weak_kernel hg (ordered_power_weak_family hg)
    (s := s) ⟨hb.1.trans_le hs.1,hs.2⟩ le
  exact ⟨FM × FM,inferInstance,p,Prod.fst,Prod.snd,pr,measurable_fst,measurable_snd,hx,hu,ord⟩

/-- Short-ratio boundedness uses no survival estimate. Only the last
specialization takes a discrete eigenfunction. -/
theorem ordered_power_short_orbit (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
    (∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ Icc b 1, ∀ A : ℝ, 0 ≤ A → ∀ f : State → ℝ, Measurable f →
      CombinedBound V (modulus Y cost (1/8)) f A →
      (∀ x, Integrable f (transition K k s x)) ∧ Measurable (act (transition K k s) f) ∧
      CombinedBound V (modulus Y cost (1/8)) (act (transition K k s) f) (D*A)) ∧
    (∀ {r : ℝ} {F₀ : State → ℝ}, discreteLimit K k b r (1/8) F₀ →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc b 1,
        spectralHolder (act (full K k s) (restoreZero 0 F₀)) L (1/8)) := by
  let K := orderedKernel.{v} i hg
  let k := powerIndex (orderedAlpha i) γ
  have actual := ordered_actual.{v} hg
  have hk : 0 ≤ k := (by norm_num : (0:ℝ) ≤ 1/2).trans (power_half actual)
  obtain ⟨C,hC,sq⟩ := Local19.actual_short_squares actual hb
  have heat : ∀ s ∈ Icc b 1, ∀ μ, heatRead K s μ :=
    fun s hs μ => ((actual_states actual).1 μ).heat s ⟨hb.1.trans_le hs.1,hs.2⟩
  have co := ordered_power_short_order.{v} hg hb
  refine ⟨short_combined_bound hb hk hC sq heat co,?_⟩
  intro r F₀ lim
  exact short_orbit_holder hb hk hC sq heat co lim

end Unified.Theory09

#check Unified.Theory09.twoStarts
#print axioms Unified.Theory09.twoStarts
#check Unified.Theory09.twoStarts_order
#print axioms Unified.Theory09.twoStarts_order
#check Unified.Theory09.ordered_pair_exists
#print axioms Unified.Theory09.ordered_pair_exists
#check Unified.Theory09.ordered_power_pair
#print axioms Unified.Theory09.ordered_power_pair
#check Unified.Theory09.ordered_power_weak_family
#print axioms Unified.Theory09.ordered_power_weak_family
#check Unified.Theory09.ordered_kernel_universe
#print axioms Unified.Theory09.ordered_kernel_universe
#check Unified.Theory09.ordered_power_short_order
#print axioms Unified.Theory09.ordered_power_short_order
#check Unified.Theory09.ordered_power_short_orbit
#print axioms Unified.Theory09.ordered_power_short_orbit
#check SHEClosed.Actual.Tight.Series.gaussian_ordered_power
#print axioms SHEClosed.Actual.Tight.Series.gaussian_ordered_power
#check SHEClosed.Actual.Tight.Series.stable_ordered_power
#print axioms SHEClosed.Actual.Tight.Series.stable_ordered_power
#check SHEClosed.Actual.Tight.Series.OrderedPaths
#print axioms SHEClosed.Actual.Tight.Series.OrderedPaths
#check Unified.Local18.Focus.variationMeas
#print axioms Unified.Local18.Focus.variationMeas
#check Unified.Local17.Physical.OrderedWeakPair
#print axioms Unified.Local17.Physical.OrderedWeakPair
#check Unified.Local17.Physical.OrderedWeakFamily
#print axioms Unified.Local17.Physical.OrderedWeakFamily
#check Unified.Local17.Physical.variation_add_of_order
#print axioms Unified.Local17.Physical.variation_add_of_order
#check Unified.Local17.Physical.ordered_actual
#print axioms Unified.Local17.Physical.ordered_actual
#check Unified.Local17.Physical.ordered_weak_kernel
#print axioms Unified.Local17.Physical.ordered_weak_kernel
#check Unified.Local17.Physical.actual_states
#print axioms Unified.Local17.Physical.actual_states
#check Unified.Local17.Physical.power_half
#print axioms Unified.Local17.Physical.power_half
#check Unified.Theory15.white_universe
#print axioms Unified.Theory15.white_universe
#check Unified.Theory15.jump_universe
#print axioms Unified.Theory15.jump_universe
#check Unified.Local19.actual_short_squares
#print axioms Unified.Local19.actual_short_squares
#check Unified.Theory09.ShortOrder
#print axioms Unified.Theory09.ShortOrder
#check Unified.Theory09.short_combined_bound
#print axioms Unified.Theory09.short_combined_bound
#check Unified.Theory09.short_orbit_holder
#print axioms Unified.Theory09.short_orbit_holder
#check Unified.Local17.Physical.OrderedWeakPair.adapted
#print axioms Unified.Local17.Physical.OrderedWeakPair.adapted
#check Unified.Local17.Physical.OrderedWeakPair.split
#print axioms Unified.Local17.Physical.OrderedWeakPair.split
#check Unified.Local17.Physical.orderedKernel
#print axioms Unified.Local17.Physical.orderedKernel
#check Unified.Local17.Physical.orderedAlpha
#print axioms Unified.Local17.Physical.orderedAlpha
#check Unified.Local17.Physical.atStart.heat
#print axioms Unified.Local17.Physical.atStart.heat
#check Unified.Local17.CombinedBound
#print axioms Unified.Local17.CombinedBound
#check Unified.Local17.Physical.discreteLimit
#print axioms Unified.Local17.Physical.discreteLimit
#check Unified.Local17.Physical.spectralHolder
#print axioms Unified.Local17.Physical.spectralHolder
