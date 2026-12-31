import L13Discrete
import OrderBorel

/- Identification at deterministic times and return to space-time.
   The current batch of source mass is kept outside the L² field.
   Localized observations need only converge in probability. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.Observations
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16 Unified.LinearInputs16.Unique
open OrderChain.Smooth (Frame frame)
open OrderChain.Discrete (Evolution Mesh DataOrder pairing)
set_option maxHeartbeats 850000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {u v b : ScalarField Ω}
    {D D' : Set ℝ} {μ μ' : Start Ω} {R R' : Source Ω} {f : ℝ → ℝ} {M : ℝ}

def atTime (D : Set ℝ) (μ : Start Ω) (R : Source Ω) (t : ℝ≥0) (f : ℝ → ℝ) (ω : Ω) :=
  (if t = 0 then ∫ y in D, f y ∂(μ ω).toMeasure else 0) +
    ∫ p in ({t} : Set ℝ≥0) ×ˢ D, f p.2 ∂(R ω).toMeasure

/-- This hypothesis compares the total batch, without using the number
    of entries at that time or an ordering of their indices. -/
def Data (P : Measure Ω) (t : ℝ≥0) (μ μ' : Start Ω) (R R' : Source Ω) :=
  ∀ᵐ ω ∂P, (μ ω).toMeasure ≤ (μ' ω).toMeasure ∧
    (R ω).toMeasure.restrict (({t} : Set ℝ≥0) ×ˢ univ) ≤
      (R' ω).toMeasure.restrict (({t} : Set ℝ≥0) ×ˢ univ)

lemma batch_order (hsub : D ⊆ D') (h : Data P t μ μ' R R')
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (hp : ∀ y, 0 ≤ f y) :
    ∀ᵐ ω ∂P, 0 ≤ atTime D μ R t f ω ∧ atTime D μ R t f ω ≤ atTime D' μ' R' t f ω := by
  filter_upwards [h] with ω hw
  have h0 : (if t = 0 then ∫ y in D, f y ∂(μ ω).toMeasure else 0) ≤
      (if t = 0 then ∫ y in D', f y ∂(μ' ω).toMeasure else 0) := by
    split
    · exact integral_mono_measure (Measure.restrict_mono hsub hw.1) (ae_of_all _ hp)
        (Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hm))
    exact le_rfl
  let B := ({t} : Set ℝ≥0) ×ˢ (univ : Set ℝ)
  have hr := Measure.restrict_mono (Set.prod_mono (Set.Subset.refl ({t}:Set ℝ≥0)) hsub) hw.2
  have hs (Z : Set ℝ) (ν : Measure (ℝ≥0 × ℝ)) :
      (ν.restrict B).restrict (({t} : Set ℝ≥0) ×ˢ Z) = ν.restrict (({t} : Set ℝ≥0) ×ˢ Z) := by
    rw [Measure.restrict_restrict_of_subset]
    exact Set.prod_mono (Set.Subset.refl _) (subset_univ _)
  rw [hs D _,hs D' _] at hr
  constructor
  · unfold atTime
    split
    · exact add_nonneg (integral_nonneg hp) (integral_nonneg fun p => hp p.2)
    exact add_nonneg le_rfl (integral_nonneg fun p => hp p.2)
  exact add_le_add h0 (integral_mono_measure hr (ae_of_all _ fun p => hp p.2)
    (Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable M
      (ae_of_all _ fun p => hm p.2)))

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {A : Heat} {K : Rows A}

theorem exchange (hu : PredictableField F u) (hv : PredictableField F v)
    (h : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ω ∂P, ∀ᵐ y ∂volume,
      0 ≤ u r.toNNReal ω y ∧ u r.toNNReal ω y ≤ v r.toNNReal ω y) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice u ω p ∧ slice u ω p ≤ slice v ω p := by
  let good := fun ω (s : ℝ) y =>
    0 ≤ u s.toNNReal ω y ∧ u s.toNNReal ω y ≤ v s.toNNReal ω y
  have hp : Tail.Pred F u := hu
  have hq : Tail.Pred F v := hv
  have hm : MeasurableSet {p : Ω × Plane | good p.1 p.2.1 p.2.2} :=
    (measurableSet_le measurable_const hp.meas).inter (measurableSet_le hp.meas hq.meas)
  have hw : MeasurableSet {p : (Ω × ℝ) × ℝ | ¬good p.1.1 p.1.2 p.2} :=
    hm.compl.preimage (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have he : MeasurableSet {p : Ω × ℝ | ∀ᵐ y ∂volume, good p.1 p.2 y} :=
    measurableSet_eq_fun (measurable_measure_prodMk_left (ν:=volume) hw) measurable_const
  have hb : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ y ∂volume, good ω s y := by
    apply (Measure.ae_ae_comm (p:=fun ω s => ∀ᵐ y ∂volume, good ω s y) he).mpr
    exact h
  filter_upwards [hb] with ω hω
  exact (Measure.ae_prod_iff_ae_ae
    (hm.preimage (measurable_const.prodMk measurable_id))).mpr hω

/-- The identification is single-domain. It does not contain a sign,
    inequality, or comparison with a second stochastic solution. -/
structure Identification (W : WhiteNoise P F) (T t : ℝ≥0) (k : ℕ) (D : Set ℝ)
    (K : Rows A) (μ : Start Ω) (R : Source Ω) (b u : ScalarField Ω) (q : ℕ → Mesh P) where
  run : ∀ n, Evolution (frame k) W (q n)
  read : ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ y, ‖f y‖ ≤ M) → MemLp f 2 volume →
    TendstoInMeasure P (fun n ω => pairing f ((run n).value ω) + atTime D μ R t f ω)
      atTop (state (SpatialInput.sequence W T k) D K μ R b 0 u f t)

/-- Field identification is only needed for almost every time. No
    point value of a space-time equivalence class is fixed in advance. -/
def Represents (W : WhiteNoise P F) (t : ℝ≥0) (k : ℕ) (D : Set ℝ)
    (u : ScalarField Ω) {q : ℕ → Mesh P} (run : ∀ n, Evolution (frame k) W (q n)) : Prop :=
  ∃ z : Ω → Rank.H, (∀ᵐ ω ∂P, ⇑(z ω) =ᵐ[volume] onD D u t ω) ∧
    TendstoInMeasure P (fun n => (run n).value) atTop z

end OrderChain.Observations
#check OrderChain.Observations.Identification
#print axioms OrderChain.Observations.batch_order
#print axioms OrderChain.Observations.exchange
