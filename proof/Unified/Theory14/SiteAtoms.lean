import Unified.Theory14.SitePRM

open MeasureTheory ProbabilityTheory Set TopologicalSpace Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {D : Finset ℤ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {L : Model D} {T : ℝ≥0}
  {N : ℤ → Ω → Measure Raw}

/-- Sum the actual site masses on inverse images under p ↦ (i,p). -/
def taggedMass (D : Finset ℤ) (N : ℤ → Ω → Measure Raw) (B : Set (Mark D)) (ω : Ω) :=
  ∑ i : ↥D, N i.val ω (sectionAt i B)

omit [MeasurableSpace Ω] in
theorem atom_le_tagged {B : Set (Mark D)} {p : Mark D} (hp : p ∈ B) (ω : Ω) :
    N p.1.val ω {p.2} ≤ taggedMass D N B ω := by
  apply le_trans (measure_mono (singleton_subset_iff.mpr (show p.2 ∈ sectionAt p.1 B from hp)))
  exact Finset.single_le_sum (f := fun i : ↥D => N i.val ω (sectionAt i B))
    (fun _ _ => zero_le) (Finset.mem_univ p.1)

def multiple (D : Finset ℤ) (N : ℤ → Ω → Measure Raw) (B : Set (ℝ × ℝ)) (t : ℝ≥0) :=
  {ω | ∃ p ∈ slab D B 0 t, 1 < N p.1.val ω {p.2}}

variable (H : SitePRM P L T N)
include H

omit [IsProbabilityMeasure P] in
theorem SitePRM.mass_version {B : Set (Mark D)} (mb : MeasurableSet B)
    (fb : intensity L T B ≠ ∞) :
    ∀ᵐ ω ∂P, taggedMass D N B ω = (total D N B ω : ℝ≥0∞) := by
  filter_upwards [ae_all_iff.mpr fun i =>
    H.version i (section_meas i mb) (section_fin i mb fb)] with ω hw
  rw [total,Finset.sum_apply,Nat.cast_sum,taggedMass]
  exact Finset.sum_congr rfl (fun i _ => hw i)

theorem SitePRM.multiple_null (B : Set (ℝ × ℝ)) (mb : MeasurableSet B)
    (fb : tail L B < ∞) (t : ℝ≥0) : P (multiple D N B t) = 0 := by
  refine rare_slab_null (L := L) (T := T) B mb fb (multiple D N B) (taggedMass D N)
    (fun _ ms fs => poisson_tail (H.meas_total ms) (H.law_total ms fs)
      (H.mass_version ms fs)) ?_ ?_ ?_ t
  · exact eq_empty_of_forall_notMem fun _ ⟨_,hp,_⟩ => hp.2.1.1.not_ge hp.2.1.2
  · rintro x y hxy ω ⟨p,hp,hm⟩
    exact ⟨p,⟨hp.1,⟨hp.2.1.1,hp.2.1.2.trans hxy⟩,hp.2.2⟩,hm⟩
  · rintro x y _ ω ⟨p,hp,hm⟩
    by_cases hx : p.2.1 ≤ x
    · exact Or.inl ⟨p,⟨hp.1,⟨hp.2.1.1,hx⟩,hp.2.2⟩,hm⟩
    have hs : p ∈ slab D B x y := ⟨hp.1,⟨lt_of_not_ge hx,hp.2.1.2⟩,hp.2.2⟩
    exact Or.inr (hm.trans_le (atom_le_tagged hs ω))

/-- No site atom has multiplicity greater than one. This uses the raw
Poisson masses, before any support-count identification. -/
theorem SitePRM.no_multiple : ∀ᵐ ω ∂P, ∀ i : ↥D, ∀ p : Raw, N i.val ω {p} ≤ 1 := by
  let Z : Set (Mark D) := univ ×ˢ {0} ×ˢ univ
  have mz : MeasurableSet Z :=
    MeasurableSet.univ.prod ((measurableSet_singleton _).prod MeasurableSet.univ)
  have hz : intensity L T Z = 0 := by
    unfold Z
    rw [intensity,Measure.prod_prod,Measure.prod_prod,dt_zero]
    simp
  have fz : intensity L T Z ≠ ∞ := hz ▸ ENNReal.zero_ne_top
  have zero : ∀ᵐ ω ∂P, total D N Z ω = 0 := by
    apply (mem_ae_iff_prob_eq_one (H.meas_total mz (measurableSet_singleton 0))).mpr
    rw [← Measure.map_apply (H.meas_total mz) (measurableSet_singleton 0),H.law_total mz fz,hz]
    simp [poissonMeasure_singleton]
  have good (n k : ℕ) := measure_eq_zero_iff_ae_notMem.mp
    (H.multiple_null _ (measurableSet_spanningSets (tail L) n)
      (measure_spanningSets_lt_top (tail L) n) (k:ℝ≥0))
  filter_upwards [zero,H.mass_version mz fz,ae_all_iff.mpr fun n => ae_all_iff.mpr (good n)]
    with ω h0 hv h i p
  by_cases hp : p.1 = 0
  · have he := atom_le_tagged (N := N) (show (i,p) ∈ Z from ⟨mem_univ _,hp,mem_univ _⟩) ω
    rw [hv,h0,Nat.cast_zero] at he
    exact he.trans zero_le_one
  obtain ⟨k,hk⟩ := exists_nat_gt p.1
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show p.2 ∈ ⋃ n, spanningSets (tail L) n by
    rw [iUnion_spanningSets]; exact mem_univ _)
  exact le_of_not_gt fun bad => h n k ⟨(i,p),⟨mem_univ _,⟨pos_of_ne_zero hp,hk.le⟩,hn⟩,bad⟩

omit [IsProbabilityMeasure P] in
/-- Countably many integer masses on a basis suffice on any finite window. -/
theorem SitePRM.atomic_window (i : ↥D) {B : Set Raw} (mb : MeasurableSet B)
    (fb : siteIntensity L T B ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂N i.val ω, p ∈ B → 1 ≤ N i.val ω {p} := by
  have cut (U : countableBasis Raw) :=
    H.version i ((isOpen_of_mem_countableBasis U.property).measurableSet.inter mb)
      (ne_top_of_le_ne_top fb (measure_mono inter_subset_right))
  filter_upwards [H.version i mb fb,ae_all_iff.mpr cut] with ω hw hcut
  have : IsFiniteMeasure ((N i.val ω).restrict B) :=
    isFiniteMeasure_restrict.mpr (hw ▸ ENNReal.natCast_ne_top _)
  have h : ∀ U : countableBasis Raw, ∃ n : ℕ, (N i.val ω).restrict B U.val = n := by
    intro U
    rw [Measure.restrict_apply (isOpen_of_mem_countableBasis U.property).measurableSet]
    exact ⟨_,hcut U⟩
  apply (ae_restrict_iff' mb).mp
  filter_upwards [MarkedPRM.unit_atoms_of_basis _ h] with p hp
  exact hp.trans (Measure.restrict_apply_le _ _)

end Unified.Theory14.Dual
