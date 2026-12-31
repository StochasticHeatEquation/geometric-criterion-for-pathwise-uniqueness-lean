import FarActual
import Unified.BridgeDomain
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}

open Unified.Stable SheTheorem

abbrev ds := (volume : Measure ℝ).comap NNReal.toReal

theorem lift_null (α : Index) {p : Ω × ℝ≥0 × ℝ → Prop}
    (hp : ∀ᵐ z ∂P.prod (ds.prod volume), p z) :
    ∀ᵐ z ∂P.prod (intensity α), p (z.1,z.2.1,z.2.2.1) := by
  letI : SigmaFinite ds := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have h1 := (Measure.quasiMeasurePreserving_fst (ν:=marks α)).ae hp
  have h2 := (measurePreserving_prodAssoc P (ds.prod (volume : Measure ℝ))
    (marks α)).symm _ |>.quasiMeasurePreserving.ae h1
  have h3 := (MeasurePreserving.id P).prod
    ((measurePreserving_prodAssoc ds (volume : Measure ℝ) (marks α)).symm _)
  exact h3.quasiMeasurePreserving.ae h2

variable (e : Label P F q H a K C c h) [F.IsComplete P] [F.IsRightContinuous]

def ScalarStable {α : Index} (D : MarkedPRM α P F) : Prop :=
  ∀ v ∈ Icc e.t 2, ∃ (g : Ω → ℝ≥0 → ℝ → ℝ) (I : ℝ≥0 → Ω → ℝ),
    Measurable[F.predictable.prod (borel ℝ)] (fun p : (ℝ≥0 × Ω) × ℝ => g p.1.2 p.1.1 p.2) ∧
    (∀ᵐ z ∂P.prod (ds.prod (volume : Measure ℝ)),
      z.2.1 ∈ Ioc e.t v → z.2.2 ∉ e.J z.2.1 → g z.1 z.2.1 z.2.2 = 0) ∧
    (∀ T : ℝ≥0, ∀ᵐ z ∂P, (∫⁻ s in Ioc 0 T, ∫⁻ y, ‖g z s y‖ₑ ^ α.val ∂volume ∂ds) < ∞) ∧
    Unified.Stable.IsIntegral D (fun z p => g z p.1 p.2.1 * max p.2.2 0) I ∧
    ∀ᵐ z ∂P, ∀ r ∈ Icc e.t v, e.X v r z = e.X v e.t z + (I r z - I e.t z)

set_option maxHeartbeats 700000 in
theorem stable_of_scalar {α : Index} {D : MarkedPRM α P F} (hd : ScalarStable e D) :
    Stable e D := by
  intro v hv
  obtain ⟨g,I,hp,hs,hc,hi,he⟩ := hd v hv
  have pred := predictable_lift (F:=F) (H:=g) hp
  have cost := (localCost_iff_amplitude (P:=P) (H:=g) α
    (fun z => pred.measurable.comp (measurable_const.prodMk measurable_id))).mpr hc
  let G : Ω × Point → ℝ := fun p => g p.1 p.2.1 p.2.2.1 * max p.2.2.2 0
  refine ⟨G,I,Unified.Stable.IsIntegral.compensated (g:=G) hi pred cost,?_,he⟩
  filter_upwards [lift_null α hs] with z hz
  intro ht hy
  unfold G
  rw [hz ht hy,zero_mul]

def ScalarWalsh (W : WhiteNoise P F) : Prop :=
  ∀ v ∈ Icc e.t 2, ∃ (g : ℝ≥0 → Ω → ℝ → ℝ) (hg : PredictableField F g)
      (I : ℝ≥0 → Ω → ℝ), LocallySquareIntegrable P g ∧ IsLocalIntegral W hg I ∧
    (∀ᵐ z ∂(volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)),
      z.1.toNNReal ∈ Ioc e.t v → z.2.2 ∉ e.J z.1.toNNReal → zeroExtendField g z = 0) ∧
    ∀ᵐ z ∂P, ∀ r ∈ Icc e.t v, e.X v r z = e.X v e.t z + (I r z - I e.t z)

theorem walsh_of_scalar {W : WhiteNoise P F} (hw : ScalarWalsh e W) : Walsh e W := by
  intro v hv
  obtain ⟨g,hg,I,hl,hi,hs,he⟩ := hw v hv
  refine ⟨g,hg,hl,hs,?_⟩
  filter_upwards [he,localIntegral_unique W hg hl hi (localIntegral_spec W hg hl).1] with z hz heq
  intro r hr
  rw [hz r hr,heq r,heq e.t]

#print axioms stable_of_scalar
#print axioms walsh_of_scalar
end FarPair
