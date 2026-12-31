import DS5R16Mate
import Unified.L15Boundary.EditInverse

/-! The inverse cut can be taken on the original completed counting
    space, for every measurable positive cut in the lower half. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First Unified.Theory11.Insertion
open scoped NNReal ENNReal Classical
namespace DS5.Push
set_option maxHeartbeats 2300000
variable {a : Index} {W : Window a} {ν : Input} {p : Point}


open DS5.Trace
open SHEUnified.PairFive.Restart (Swap)
open Group17.StableArray (futureArray)

variable {b c : Switch W} {r : ℝ≥0} {C : Set (Sample a)}

def image (c : Switch W) (C : Set (Sample a)) :=
  (c.active ∪ (usable W)ᶜ) ∩ c.transform ⁻¹' C

theorem image_meas (rate : c.rate)
    (before : ∀ p ∈ W.carrier, p.1 ≤ r) (mc : MeasurableSet[F a r] C) :
    MeasurableSet[F a r] (image c C) := by
  have m : MeasurableSet[F a r] (usable W)ᶜ :=
    Filtration.IsComplete.measurableSet_of_null (𝓕:=F a) (μ:=probLaw a)
      (ae_iff.mp (ready_ae W)) r
  exact ((c.active_meas before).union m).inter (causal (c.trace rate) r mc)

theorem image_only (rate : c.rate) :
    ((probLaw a).restrict (image c C)).map c.transform ≤ probLaw a := by
  have on : (image c C) =ᵐ[probLaw a] image c C ∩ c.active := by
    filter_upwards [ready_ae W] with x hx
    exact ⟨fun h => ⟨h,h.1.resolve_right (not_not.mpr hx)⟩,fun h => h.1⟩
  rw [Measure.restrict_congr_set on]
  have bound := completed_cut (c.trace rate) (c.cost rate)
    (E:=image c C ∩ c.active) inter_subset_right
  simpa only [Switch.transform,ENNReal.coe_one,one_smul] using bound

theorem swaps (go : sends b c) (back : sends c b) (h₁ : b.rate) (h₂ : c.rate)
    (before : ∃ t : ℝ≥0, t < r ∧ ∀ p ∈ W.carrier, p.1 ≤ t)
    (mc : MeasurableSet[F a r] C) (inside : C ⊆ b.active) :
    Swap (probLaw a) (F a) r (futureArray (driver a) r) C (image c C) b.transform c.transform ∧
      MapsTo b.transform C (image c C) := by
  have lt : ∀ p ∈ W.carrier, p.1 ≤ r := by
    obtain ⟨t,l,e⟩ := before
    exact fun p hp => (e p hp).trans l.le
  have md := image_meas h₂ lt mc
  have mb : Measurable b.transform := meas (b.trace h₁)
  have mi : Measurable c.transform := meas (c.trace h₂)
  have take : MapsTo b.transform C (image c C) := by
    intro x h
    obtain ⟨e,s⟩ := Switch.mates go x (inside h)
    exact ⟨s,show c.transform (b.transform x) ∈ C by rw [e]; exact h⟩
  have left : ∀ᵐ x ∂(probLaw a).restrict C, c.transform (b.transform x) = x := by
    filter_upwards [ae_restrict_mem ((F a).le r _ mc)] with x hx
    exact (Switch.mates go x (inside hx)).1
  have right : ∀ᵐ x ∂(probLaw a).restrict (image c C), b.transform (c.transform x) = x := by
    filter_upwards [ae_restrict_mem ((F a).le r _ md),ae_restrict_of_ae (ready_ae W)] with x hx hv
    exact (Switch.mates back x (hx.1.resolve_right (not_not.mpr hv))).1
  refine ⟨⟨⟨mc,⟨mb.aemeasurable,1,completed_cut (b.trace h₁) (b.cost h₁) inside⟩,
    fun S hS => mc.inter (causal (b.trace h₁) r hS),ae_restrict_of_ae (b.future h₁ before)⟩,
    md,mb,mi,fun S hS => md.inter (causal (c.trace h₂) r hS),left,right,1,?_⟩,take⟩
  rw [ENNReal.coe_one,one_smul]
  refine Measure.le_iff.mpr fun B hB => ?_
  rw [Measure.map_apply mb hB,Measure.restrict_apply (mb hB)]
  have sub : B ≤ᵐ[(probLaw a).restrict (image c C)]
      c.transform ⁻¹' (b.transform ⁻¹' B ∩ C) := by
    filter_upwards [right,ae_restrict_mem ((F a).le r _ md)] with x hr hx hb
    exact ⟨show b.transform (c.transform x) ∈ B by rw [hr]; exact hb,hx.2⟩
  refine (measure_mono_ae sub).trans ?_
  rw [← Measure.map_apply mi ((mb hB).inter ((F a).le r _ mc))]
  exact image_only h₂ _

variable {ε d : ℝ} {T : Set ℝ≥0} {X : Set ℝ}
  (box : W.carrier = T ×ˢ (X ×ˢ bandAt ε d)) (he : 0 < ε) (hd : 0 < d)

theorem stable_swap
    (before : ∃ t : ℝ≥0, t < r ∧ ∀ p ∈ W.carrier, p.1 ≤ t)
    (mc : MeasurableSet[F a r] C) (inside : C ⊆ (up W box he hd).active) :
    let θ := (up W box he hd).transform
    let η := (down W box he hd).transform
    let D := image (down W box he hd) C
    Swap (probLaw a) (F a) r (futureArray (driver a) r) C D θ η ∧ MapsTo θ C D :=
  swaps (rising box he hd) (falling box he hd) (stream_price W box he hd)
    (back_price W box he hd) before mc inside

#print axioms swaps
#print axioms stable_swap
end DS5.Push
