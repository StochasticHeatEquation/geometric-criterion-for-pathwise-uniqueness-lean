import Unified.Theory14.Active

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {D : Finset ℤ} {L : Model D} {T : ℝ≥0} {Ω : Type}
    {N : ℤ → Ω → Measure Raw} {τ : Ω → WithTop ℝ≥0}
    {X U : ℝ≥0 × Ω → ℤ → ℝ} {ω : Ω}

/-- Theory13 integrates its compensator over the whole threshold axis.
Restrict this same measure before using the positive-threshold point law. -/
def positiveAxis : Set Raw := univ ×ˢ univ ×ˢ Ioi 0

theorem axis_meas : MeasurableSet positiveAxis :=
  MeasurableSet.univ.prod (MeasurableSet.univ.prod measurableSet_Ioi)

def positive (N : ℤ → Ω → Measure Raw) (i : ℤ) (ω : Ω) :=
  (N i ω).restrict positiveAxis

theorem positive_atom (N : ℤ → Ω → Measure Raw) (i : ℤ) (ω : Ω)
    {p : Raw} (h : 0 < p.2.2) : positive N i ω {p} = N i ω {p} := by
  rw [positive,Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_self_of_subset_left (singleton_subset_iff.mpr (show p ∈ positiveAxis from ⟨mem_univ _,mem_univ _,h⟩))]

theorem arrivals_positive (L : Model D) (N : ℤ → Ω → Measure Raw) (τ : Ω → WithTop ℝ≥0)
    (U : ℝ≥0 × Ω → ℤ → ℝ) (ω : Ω) :
    arrivals L (positive N) τ U ω = arrivals L N τ U ω := by
  ext a
  constructor
  · rintro ⟨hi,hp,ha,hb⟩
    rw [positive_atom N _ _ ha] at hp
    exact ⟨hi,hp,ha,hb⟩
  · rintro ⟨hi,hp,ha,hb⟩
    exact ⟨hi,(positive_atom N _ _ ha).symm ▸ hp,ha,hb⟩

theorem changes.positive_axis (h : changes L N τ X U ω) : changes L (positive N) τ X U ω := by
  intro r ne
  obtain ⟨i,hi,p,hp,hm,ha,hb⟩ := h r ne
  exact ⟨i,hi,p,hp,(positive_atom N i ω ha).symm ▸ hm,ha,hb⟩

theorem Coordinates.positive_axis (h : Coordinates L T N τ X U ω) :
    Coordinates L T (positive N) τ X U ω where
  right := h.right
  eqn := by rw [arrivals_positive]; exact h.eqn
  jump := by rw [arrivals_positive]; exact h.jump

def fullIntensity (L : Model D) (T : ℝ≥0) : Measure Raw :=
  (dt T).prod ((K L).prod (volume : Measure ℝ))

theorem restrict_intensity (L : Model D) (T : ℝ≥0) :
    (fullIntensity L T).restrict positiveAxis = siteIntensity L T := by
  rw [fullIntensity,positiveAxis,← Measure.prod_restrict,← Measure.prod_restrict,
    Measure.restrict_univ,Measure.restrict_univ]
  rfl

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- Sufficient full-axis laws. The adapter also works directly with a
Poisson law for the positive restriction if no other marks are specified. -/
structure AxisPRM (P : Measure Ω) (L : Model D) (T : ℝ≥0)
    (N : ℤ → Ω → Measure Raw) : Prop where
  measurable : ∀ i : ↥D, Measurable (N i.val)
  poisson : ∀ (i : ↥D) (B : Set Raw), MeasurableSet B → fullIntensity L T B ≠ ∞ →
    P.map (fun ω => N i.val ω B) =
      (poissonMeasure (fullIntensity L T B).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞))
  increments : ∀ (i : ↥D) n (B : Fin n → Set Raw), (∀ j, MeasurableSet (B j)) →
    (∀ j, fullIntensity L T (B j) ≠ ∞) → Pairwise (fun j k => Disjoint (B j) (B k)) →
    iIndepFun (fun j ω => N i.val ω (B j)) P
  sites : iIndepFun (fun i : ↥D => N i.val) P

theorem AxisPRM.toSite (H : AxisPRM P L T N) : SitePRM P L T (positive N) := by
  have hm : Measurable (fun μ : Measure Raw => μ.restrict positiveAxis) := by
    apply Measure.measurable_of_measurable_coe
    intro B mb
    simp_rw [Measure.restrict_apply mb]
    exact Measure.measurable_coe (mb.inter axis_meas)
  have eq (B : Set Raw) (mb : MeasurableSet B) :
      fullIntensity L T (B ∩ positiveAxis) = siteIntensity L T B := by
    rw [← Measure.restrict_apply mb,restrict_intensity]
  refine ⟨fun i => hm.comp (H.measurable i),?_,?_,H.sites.comp (fun _ μ => μ.restrict positiveAxis)
    (fun _ => hm)⟩
  · intro i B mb fb
    simp_rw [positive,Measure.restrict_apply mb]
    rw [H.poisson i _ (mb.inter axis_meas) (by rwa [eq B mb]),eq B mb]
  · intro i n B mb fb hd
    have hi := H.increments i n (fun j => B j ∩ positiveAxis)
      (fun j => (mb j).inter axis_meas) (fun j => by rw [eq _ (mb j)]; exact fb j)
      (fun _ _ h => (hd h).mono inter_subset_left inter_subset_left)
    have he (j : Fin n) (w : Ω) : positive N i.val w (B j) = N i.val w (B j ∩ positiveAxis) :=
      Measure.restrict_apply (mb j)
    simp_rw [he]
    exact hi

end Unified.Theory14.Dual
