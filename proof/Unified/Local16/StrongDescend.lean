import Unified.Local16.StrongEqualWalsh
import Unified.Local16.StrongEqualMarks

/- Descend each tested equation, preserving the original filtration and
noise. Reflection is proved for the actual extension in StrongReflect.
The chosen density is always the strict-past reader of the descended path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance Descend_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩


open SheTheorem
open SHEUnified.Group22.PathReader (leftDensity predictable time fromPath fromPath_measurable
  reader_rn samples_limit)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 l} {p : Δ → Ω}
    {δ : Stable.Index} {a γ : ℝ} {μ : State} {X : Ω → Cad}
    {Y : Paths.Process Δ} {u : Paths.Field Ω} {v : Paths.Field Δ}

open Couple (walsh_lift white_pred white_local compensated_lift pred_prod_lift marked_pred_lift)
open Gaussian Stable
variable [F.IsComplete P] [G.IsComplete Q] [F.IsRightContinuous] [G.IsRightContinuous]

set_option maxHeartbeats 900000 in
theorem white_descend {W : WhiteNoise P F} {V : WhiteNoise Q G} {b : Fixed 2}
    (mp : MeasurePreserving p Q P) (hd : Reflects p Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) p)
    (hn : ∀ A, (fun z => W.value A (p z)) =ᵐ[Q] V.value A)
    (hx : Measurable X) (had : Adapted F (track X))
    (y : WhitePath V b.scheme γ μ Y v) (he : ∀ᵐ w ∂Q, ∀ t, (X (p w)).val t = Y t w) :
    WhitePath W b.scheme γ μ (track X) (leftDensity (track X)) := by
  let a := leftDensity (track X)
  have h := reflect_data hd hx had y.data he
  have hs := sections_of_data mp h y.data he
  refine ⟨y.range,h,fun f hf => ?_⟩
  obtain ⟨h0,hl,hf'⟩ := y.equation f hf
  let H := integrand 1 (amplitude b.scheme γ a) (fun z => f z.2)
  let K := integrand 1 (amplitude b.scheme γ v) (fun z => f z.2)
  have hH : PredictableField F H := predictable_integrand
    (amplitude_pred b.scheme γ h.predictable) 1 (hf.1.continuous.measurable.comp measurable_snd)
  have hK : PredictableField G K := predictable_integrand
    (amplitude_pred b.scheme γ y.data.predictable) 1 (hf.1.continuous.measurable.comp measurable_snd)
  have hk : EqualField Q K (fun t z => H t (p z)) := by
    filter_upwards [hs] with z hz
    filter_upwards [hz] with t ht
    filter_upwards [ht] with x hxt
    change v t.toNNReal z x = a t.toNNReal (p z) x at hxt
    simp only [K,H,integrand,amplitude,Fixed.scheme,hxt]
  have hl' : LocallySquareIntegrable P H := by
    intro T
    apply hd
    filter_upwards [hl T,hk.energy] with z hz hw
    change pathEnergy (fun t w => H t (p w)) T z ≠ ∞
    rw [← hw T]
    exact hz
  have hI := walsh_lift mp ha hn hH hl'
  have heq := walsh_same_field V hK (white_pred ha hH) hl (white_local mp hl') hk
  refine ⟨h0,hl',hd _ ?_⟩
  filter_upwards [hf',he,hI,heq] with z hz hw hi he' t
  have ht : ∀ s, Y s z = track X s (p z) := fun s => (hw s).symm
  have hD : drift Y f z = drift (track X) f (p z) := by
    funext s
    simp only [drift,ht]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hz t
  rw [ht t] at h₁ h₂ h₄
  rw [hD] at h₃ h₄
  have hN : localIntegral V hK hl t z = localIntegral W hH hl' t (p z) :=
    (he' t).trans (hi t).symm
  rw [hN] at h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

set_option maxHeartbeats 900000 in
theorem marked_descend {D : MarkedPRM δ P F} {J : MarkedPRM δ Q G} {b : Fixed δ.val}
    (mp : MeasurePreserving p Q P) (hd : Reflects p Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) p)
    (hn : ∀ A, (fun z => D.count A (p z)) =ᵐ[Q] J.count A)
    (hx : Measurable X) (had : Adapted F (track X))
    (y : MarkedPath J b.scheme γ μ Y v) (he : ∀ᵐ w ∂Q, ∀ t, (X (p w)).val t = Y t w) :
    MarkedPath D b.scheme γ μ (track X) (leftDensity (track X)) := by
  let a := leftDensity (track X)
  have h := reflect_data hd hx had y.data he
  have hs := sections_of_data mp h y.data he
  refine ⟨y.range,h,fun f hf => ?_⟩
  obtain ⟨h0,I,hI,hi⟩ := y.equation f hf
  let H := fun z : Ω × Point => markField 1 (amplitude b.scheme γ a) f z.1 z.2
  have hH : MarkedPredictable F H := markField_predictable
    (amplitude_pred b.scheme γ h.predictable) 1 hf.1.continuous.measurable
  have ha' : Paths.PredictableField F.predictable a := h.predictable
  have hp : Paths.PredictableField G.predictable (fun t z => a t (p z)) := by
    unfold Paths.PredictableField at ha' ⊢
    exact Measurable.comp (g:=fun z : (ℝ≥0 × Ω) × ℝ => a z.1.1 z.1.2 z.2)
      (f:=Prod.map (Prod.map id p) id) ha' (pred_prod_lift (E:=ℝ) ha)
  have hJ : Compensated J (fun z => H (p z.1,z.2)) I :=
    hI.congr_field (marked_pred_lift ha hH)
      (same_marks y.data.predictable hp hs hf.1.continuous.measurable b γ)
  have hl : LocalCost δ P H := fun T => hd _ (hJ.localCost T)
  obtain ⟨L,hL,_⟩ := (D.exists_compensated_iff hH).mpr hl
  have eq := hJ.unique (compensated_lift mp ha hn hL)
  refine ⟨h0,L,hL,hd _ ?_⟩
  filter_upwards [hi,he,eq] with z hz hw he' t
  have ht : ∀ s, Y s z = track X s (p z) := fun s => (hw s).symm
  have hD : drift Y f z = drift (track X) f (p z) := by
    funext s
    simp only [drift,ht]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hz t
  rw [ht t] at h₁ h₂ h₄
  rw [hD] at h₃ h₄
  rw [he' t] at h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

end Unified.Local16.Strong

#check @Unified.Local16.Strong.white_descend
#print axioms Unified.Local16.Strong.white_descend
#check @Unified.Local16.Strong.marked_descend
#print axioms Unified.Local16.Strong.marked_descend
