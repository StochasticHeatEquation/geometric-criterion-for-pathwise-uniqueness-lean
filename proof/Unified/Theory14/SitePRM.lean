import Unified.Theory14.PoissonRows

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {D : Finset ℤ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {L : Model D} {T : ℝ≥0}
  {N : ℤ → Ω → Measure Raw}

def siteIntensity (L : Model D) (T : ℝ≥0) : Measure Raw := (dt T).prod (tail L)

instance siteSigma (L : Model D) (T : ℝ≥0) : SigmaFinite (siteIntensity L T) := by
  unfold siteIntensity
  infer_instance

/-- Independent random measures at the original lattice sites. The law
is stated for the actual extended-real masses, before any choice of
natural counts or construction of a tagged support. -/
structure SitePRM (P : Measure Ω) (L : Model D) (T : ℝ≥0)
    (N : ℤ → Ω → Measure Raw) : Prop where
  measurable : ∀ i : ↥D, Measurable (N i.val)
  poisson : ∀ (i : ↥D) (B : Set Raw), MeasurableSet B → siteIntensity L T B ≠ ∞ →
    P.map (fun ω => N i.val ω B) =
      (poissonMeasure (siteIntensity L T B).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞))
  increments : ∀ (i : ↥D) n (B : Fin n → Set Raw), (∀ j, MeasurableSet (B j)) →
    (∀ j, siteIntensity L T (B j) ≠ ∞) → Pairwise (fun j k => Disjoint (B j) (B k)) →
    iIndepFun (fun j ω => N i.val ω (B j)) P
  sites : iIndepFun (fun i : ↥D => N i.val) P

def natMass (z : ℝ≥0∞) : ℕ := ⌊z.toReal⌋₊

theorem measurable_natMass : Measurable natMass :=
  measurable_id.ennreal_toReal.nat_floor

theorem natMass_cast (n : ℕ) : natMass n = n := by simp [natMass]

def windowCount (N : ℤ → Ω → Measure Raw) (i : ℤ) (B : Set Raw) (ω : Ω) :=
  natMass (N i ω B)

variable (H : SitePRM P L T N)
include H

omit [IsProbabilityMeasure P] in
theorem SitePRM.meas_count (i : ↥D) {B : Set Raw} (mb : MeasurableSet B) :
    Measurable (windowCount N i.val B) :=
  measurable_natMass.comp ((Measure.measurable_coe mb).comp (H.measurable i))

omit [IsProbabilityMeasure P] in
theorem SitePRM.version (i : ↥D) {B : Set Raw} (mb : MeasurableSet B)
    (fb : siteIntensity L T B ≠ ∞) :
    ∀ᵐ ω ∂P, N i.val ω B = (windowCount N i.val B ω : ℝ≥0∞) := by
  have hm : Measurable (fun ω => N i.val ω B) := (Measure.measurable_coe mb).comp (H.measurable i)
  have h : ∀ᵐ z ∂P.map (fun ω => N i.val ω B), z = (natMass z : ℝ≥0∞) := by
    rw [H.poisson i B mb fb]
    apply (ae_map_iff Measurable.of_discrete.aemeasurable
      (measurableSet_eq_fun measurable_id
        ((Measurable.of_discrete (f := fun n : ℕ => (n : ℝ≥0∞))).comp measurable_natMass))).mpr
    exact ae_of_all _ fun n => by simp [natMass_cast]
  exact ae_of_ae_map hm.aemeasurable h

omit [IsProbabilityMeasure P] in
theorem SitePRM.law (i : ↥D) {B : Set Raw} (mb : MeasurableSet B)
    (fb : siteIntensity L T B ≠ ∞) :
    P.map (windowCount N i.val B) = poissonMeasure (siteIntensity L T B).toNNReal := by
  have hm : Measurable (fun ω => N i.val ω B) := (Measure.measurable_coe mb).comp (H.measurable i)
  change P.map (natMass ∘ (fun ω => N i.val ω B)) = _
  rw [← Measure.map_map measurable_natMass hm,H.poisson i B mb fb,
    Measure.map_map measurable_natMass Measurable.of_discrete]
  have eq : (natMass ∘ (fun n : ℕ => (n : ℝ≥0∞))) = id := funext natMass_cast
  rw [eq,Measure.map_id]

omit H in
def sectionAt (i : ↥D) (B : Set (Mark D)) : Set Raw := Prod.mk i ⁻¹' B

omit H in
theorem section_meas (i : ↥D) {B : Set (Mark D)} (mb : MeasurableSet B) :
    MeasurableSet (sectionAt i B) := measurable_prodMk_left mb

omit H in
theorem intensity_sections {B : Set (Mark D)} (mb : MeasurableSet B) :
    intensity L T B = ∑ i : ↥D, siteIntensity L T (sectionAt i B) := by
  rw [intensity,Measure.prod_apply mb,lintegral_count,tsum_fintype]
  rfl

omit H in
theorem section_fin (i : ↥D) {B : Set (Mark D)} (mb : MeasurableSet B)
    (fb : intensity L T B ≠ ∞) : siteIntensity L T (sectionAt i B) ≠ ∞ := by
  rw [intensity_sections mb] at fb
  exact ne_top_of_le_ne_top fb (Finset.single_le_sum (f := fun j => siteIntensity L T (sectionAt j B)) (fun _ _ => zero_le) (Finset.mem_univ i))

omit H in
def total (D : Finset ℤ) (N : ℤ → Ω → Measure Raw) (B : Set (Mark D)) : Ω → ℕ :=
  ∑ i : ↥D, windowCount N i.val (sectionAt i B)

omit [IsProbabilityMeasure P] in
theorem SitePRM.meas_total {B : Set (Mark D)} (mb : MeasurableSet B) :
    Measurable (total D N B) := by
  have eq : total D N B = fun ω => ∑ i : ↥D, windowCount N i.val (sectionAt i B) ω := by
    funext ω
    rw [total,Finset.sum_apply]
  rw [eq]
  exact Finset.measurable_fun_sum Finset.univ (fun i _ => H.meas_count i (section_meas i mb))

theorem SitePRM.law_total {B : Set (Mark D)} (mb : MeasurableSet B)
    (fb : intensity L T B ≠ ∞) :
    P.map (total D N B) = poissonMeasure (intensity L T B).toNNReal := by
  have hi : iIndepFun (fun i : ↥D => windowCount N i.val (sectionAt i B)) P :=
    H.sites.comp (fun i μ => natMass (μ (sectionAt i B)))
      (fun i => measurable_natMass.comp (Measure.measurable_coe (section_meas i mb)))
  rw [intensity_sections mb,ENNReal.toNNReal_sum (fun i _ => section_fin i mb fb)]
  exact (sum_poisson (fun i => H.meas_count i (section_meas i mb)) hi
    (fun i => H.law i (section_meas i mb) (section_fin i mb fb)) Finset.univ).map_eq

theorem SitePRM.disjoint_total {n : ℕ} (B : Fin n → Set (Mark D))
    (mb : ∀ j, MeasurableSet (B j)) (fb : ∀ j, intensity L T (B j) ≠ ∞)
    (hd : Pairwise (fun j k => Disjoint (B j) (B k))) :
    iIndepFun (fun j => total D N (B j)) P := by
  let X (i : ↥D) (j : Fin n) := windowCount N i.val (sectionAt i (B j))
  have rows : iIndepFun (fun i ω j => X i j ω) P :=
    H.sites.comp (fun i μ j => natMass (μ (sectionAt i (B j))))
      (fun i => measurable_pi_iff.mpr fun j =>
        measurable_natMass.comp (Measure.measurable_coe (section_meas i (mb j))))
  have inside (i : ↥D) : iIndepFun (X i) P := by
    have hi := H.increments i n (fun j => sectionAt i (B j)) (fun j => section_meas i (mb j))
      (fun j => section_fin i (mb j) (fb j))
      (fun _ _ hjk => (hd hjk).preimage (Prod.mk i))
    exact hi.comp (fun _ => natMass) (fun _ => measurable_natMass)
  have hc := columns X (fun i j => H.meas_count i (section_meas i (mb j))) rows inside
  have h := hc.comp (fun _ z => ∑ i : ↥D, z i) (fun _ => measurable_of_countable _)
  have eq (j : Fin n) : total D N (B j) = fun ω => ∑ i, X i j ω := by
    funext ω
    rw [total,Finset.sum_apply]
  simp_rw [eq]
  exact h

end Unified.Theory14.Dual
