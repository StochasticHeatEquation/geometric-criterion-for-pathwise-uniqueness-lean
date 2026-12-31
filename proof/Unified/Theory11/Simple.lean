-- Reuse Local16/TimeSimple.lean at 987a1a175c0c7d04d69e8c188d70b8cd7fc19e2a.
-- Namespace isolated for the per-group Lake build. Proof bodies unchanged.
import Unified.ResolvePoissonFinite
import Unified.PoissonJump
import Unified.PoissonUnit

/-! Time simplicity for the original PRM from its window laws.
The collision event need not be assumed measurable. Its outer measure is
controlled on each slab by the second factorial moment. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory11

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F)

theorem double_bound (A : Window a) :
    P.real {ω | 1 < D.N ω A.carrier} ≤ ((intensity a).real A.carrier)^2 := by
  obtain ⟨h,h1,h2⟩ := D.count_moments A
  have hi := h.integrable (by norm_num)
  have hj := h.integrable_sq
  let f := fun ω => (D.count A ω : ℝ)^2 - (D.count A ω : ℝ)
  have hf : 0 ≤ᵐ[P] f := ae_of_all _ fun ω => by
    change (0 : ℝ) ≤ (D.count A ω : ℝ)^2 - (D.count A ω : ℝ)
    by_cases hz : D.count A ω = 0
    · simp [hz]
    have hge : (1:ℝ) ≤ D.count A ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    nlinarith [sq_nonneg ((D.count A ω : ℝ) - 1)]
  have he := mul_meas_ge_le_integral_of_nonneg hf (hj.sub hi) 1
  unfold f at he
  rw [one_mul, integral_sub hj hi, h2, h1, add_sub_cancel_right] at he
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) he
  filter_upwards [D.version A] with ω hω
  intro ho
  change 1 < D.N ω A.carrier at ho
  rw [hω] at ho
  have hgt : 1 < D.count A ω := by exact_mod_cast ho
  have hge : (2:ℝ) ≤ D.count A ω := by exact_mod_cast Nat.succ_le_of_lt hgt
  change (1:ℝ) ≤ (D.count A ω : ℝ)^2 - (D.count A ω : ℝ)
  nlinarith

def collision (A : Window a) (t : ℝ≥0) :=
  {ω | ∃ r : ℝ≥0, 0 < r ∧ r ≤ t ∧ 1 < D.N ω (A.carrier ∩ {p : Point | p.1 = r})}

theorem collision_null (A : Window a) (t : ℝ≥0) : P (collision D A t) = 0 := by
  have hc : Continuous (mass A) := continuous_iff_continuousAt.mpr fun r =>
    (ENNReal.continuousAt_toReal (mass_fin A r)).comp
      (clockMass_continuous A.finite).continuousAt
  have hm : Monotone (mass A) := fun _ y hxy =>
    ENNReal.toReal_mono (mass_fin A y) (clockMass_mono a A.carrier hxy)
  have hz : collision D A 0 = ∅ := by
    ext ω
    exact ⟨fun ⟨_,hr,hr',_⟩ => (hr.not_ge hr').elim, fun h => h.elim⟩
  apply (measureReal_eq_zero_iff (measure_ne_top P _)).mp
  rw [← measureReal_empty (μ := P), ← hz]
  apply bisect (f := fun r => P.real (collision D A r)) hc hm (show 0 ≤ t from bot_le) 1
  intro x y _ hxy
  have hsub : collision D A x ⊆ collision D A y :=
    fun _ ⟨r,hr,hx,h⟩ => ⟨r,hr,hx.trans hxy,h⟩
  have hcov : collision D A y ⊆ collision D A x ∪ {ω | 1 < D.N ω (slab A x y).carrier} := by
    rintro ω ⟨r,hr,hy,h⟩
    by_cases hx : r ≤ x
    · exact Or.inl ⟨r,hr,hx,h⟩
    refine Or.inr (lt_of_lt_of_le h (measure_mono ?_))
    intro p hp
    have he : p.1 = r := hp.2
    exact ⟨hp.1, he.trans_le hy, fun hp' => hx (he.symm.trans_le hp')⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hsub)), sub_le_iff_le_add, one_mul, add_comm,
    ← mass_diff A hxy]
  exact (measureReal_mono hcov).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (double_bound D _)))

theorem time_simple :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → D.N ω {p : Point | p.1 = t} ≤ 1 := by
  have h (n k : ℕ) := measure_eq_zero_iff_ae_notMem.mp
    (collision_null D (exhaustion a n) (k:ℝ≥0))
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (h n)] with ω hw
  intro t ht
  obtain ⟨k,hk⟩ := exists_nat_gt t
  let s := fun n => spanningSets (intensity a) n ∩ {p : Point | p.1 = t}
  have hs : Monotone s := fun _ _ h => inter_subset_inter (monotone_spanningSets _ h) (Subset.rfl)
  have hu : (⋃ n, s n) = {p : Point | p.1 = t} := by
    simp only [s, ← iUnion_inter, iUnion_spanningSets, univ_inter]
  rw [← hu, hs.measure_iUnion]
  exact iSup_le fun n => le_of_not_gt fun hn => hw n k ⟨t,ht,hk.le,hn⟩

-- From Theory14.Support at 24fb51a9f, generalized universe of the sample space.
variable {M : Type} [MeasurableSpace M]
/-- Pull back the actual atoms along the mark embedding. -/
def atoms (e : M → Point) (μ : Measure Point) := {x | μ {e x} ≠ 0}

theorem time_inj (D : MarkedPRM a P F) {e : M → Point} (he : MeasurableEmbedding e) :
    ∀ᵐ ω ∂P, InjOn (fun x => ((e x).1 : ℝ)) (atoms e (D.N ω)) := by
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [time_simple D,D.all_atoms_ge_one,hz] with ω hs hu h0
  intro x hx y hy hxy
  have ht : (e x).1 = (e y).1 := NNReal.coe_injective hxy
  have hpos : 0 < (e x).1 := pos_of_ne_zero fun h =>
    hx (measure_mono_null (singleton_subset_iff.mpr h) h0)
  by_contra hne
  have hdis : Disjoint ({e x} : Set Point) {e y} :=
    disjoint_singleton.mpr (he.injective.ne hne)
  have hsub : ({e x} : Set Point) ∪ {e y} ⊆ {q | q.1 = (e x).1} :=
    union_subset (singleton_subset_iff.mpr rfl) (singleton_subset_iff.mpr ht.symm)
  have h : (1 : ℝ≥0∞) + 1 ≤ 1 := by
    apply (add_le_add (hu _ hx) (hu _ hy)).trans
    rw [← measure_union hdis (measurableSet_singleton _)]
    exact (measure_mono hsub).trans (hs _ hpos)
  norm_num at h

theorem finite_atoms {μ : Measure Point} (hu : ∀ p, μ {p} ≠ 0 → 1 ≤ μ {p})
    {e : M → Point} (he : MeasurableEmbedding e) (A : Set M) (k : ℕ)
    (hc : μ (e '' A) = k) : (atoms e μ ∩ A).Finite := by
  classical
  by_contra inf
  obtain ⟨s,hs,hfin,hcard⟩ := Set.Infinite.exists_subset_ncard_eq inf (k+1)
  have hd : PairwiseDisjoint (↑hfin.toFinset) (fun x => ({e x} : Set Point)) :=
    fun _ _ _ _ h => disjoint_singleton.mpr (he.injective.ne h)
  have hle : (↑hfin.toFinset.card : ℝ≥0∞) ≤ k := by
    calc
      _ = ∑ _x ∈ hfin.toFinset, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ x ∈ hfin.toFinset, μ {e x} := Finset.sum_le_sum fun x hx =>
        hu _ (hs (hfin.mem_toFinset.mp hx)).1
      _ ≤ k := by
        rw [← measure_biUnion_finset hd (fun _ _ => measurableSet_singleton _), ← hc]
        apply measure_mono
        refine iUnion₂_subset fun x hx => singleton_subset_iff.mpr ?_
        exact mem_image_of_mem e (hs (hfin.mem_toFinset.mp hx)).2
  have h : hfin.toFinset.card ≤ k := by exact_mod_cast hle
  rw [← Set.ncard_eq_toFinset_card s hfin,hcard] at h
  omega

end Unified.Theory11
