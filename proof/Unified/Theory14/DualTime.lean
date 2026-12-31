import Unified.Theory14.TaggedLaw

open MeasureTheory ProbabilityTheory Set Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Finset ℤ} (L : Model D)

def K := L.κ.restrict (Ici L.ε)

instance finite_K : IsFiniteMeasure (K L) := by
  constructor
  have h := L.moment.measure_ge_lt_top L.hε
  change L.κ.restrict (Ici L.ε) (Ici L.ε) < ∞ at h
  simpa only [K,Measure.restrict_apply measurableSet_Ici,inter_self,
    Measure.restrict_apply_univ] using h

def tail := (K L).prod ((volume : Measure ℝ).restrict (Ioi 0))

instance sigma_tail : SigmaFinite (tail L) := by unfold tail; infer_instance

/-- Horizon convention of Theory13.Horizon.clock. -/
def dt (T : ℝ≥0) : Measure ℝ≥0 :=
  (volume.restrict (Ioc 0 (T : ℝ))).map Real.toNNReal

instance finite_dt (T : ℝ≥0) : IsFiniteMeasure (dt T) := Measure.isFiniteMeasure_map _ _

theorem dt_zero (T : ℝ≥0) : dt T {0} = 0 := by
  rw [dt,Measure.map_apply measurable_real_toNNReal (measurableSet_singleton _),
    Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton _))]
  refine measure_mono_null ?_ (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))
  intro s hs
  have h : s.toNNReal = 0 := hs.1
  exact (Real.coe_toNNReal s hs.2.1.le).symm.trans (congrArg NNReal.toReal h)

/-- Counting measure on sites times ds|(0,T] κ|[ε,∞)(dz) da|(0,∞). -/
def intensity (T : ℝ≥0) : Measure (Mark D) := Measure.count.prod ((dt T).prod (tail L))

instance sigma_intensity (T : ℝ≥0) : SigmaFinite (intensity L T) := by unfold intensity; infer_instance

def slab (D : Finset ℤ) (B : Set (ℝ × ℝ)) (x y : ℝ≥0) : Set (Mark D) :=
  univ ×ˢ Ioc x y ×ˢ B

theorem slab_mass (T : ℝ≥0) (B : Set (ℝ × ℝ)) (x y : ℝ≥0) :
    intensity L T (slab D B x y) ≤
      Measure.count (univ : Set ↥D) * (ENNReal.ofReal ((y:ℝ) - x) * tail L B) := by
  rw [intensity,slab,Measure.prod_prod,Measure.prod_prod,dt,
    Measure.map_apply measurable_real_toNNReal measurableSet_Ioc,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioc),← Real.volume_Ioc]
  apply mul_le_mul_right
  apply mul_le_mul_left
  apply measure_mono
  intro s hs
  have h : s.toNNReal ∈ Ioc x y := hs.1
  rw [← Real.coe_toNNReal s hs.2.1.le]
  exact ⟨NNReal.coe_lt_coe.mpr h.1,NNReal.coe_le_coe.mpr h.2⟩

/-- A Poisson tail bound applicable both before and after identifying
the atoms of a random measure with the points of its support. -/
theorem poisson_tail {C : Ω → ℕ} {r : ℝ≥0} (mc : Measurable C)
    (law : P.map C = poissonMeasure r) {mass : Ω → ℝ≥0∞}
    (ver : ∀ᵐ ω ∂P, mass ω = (C ω : ℝ≥0∞)) :
    P.real {ω | 1 < mass ω} ≤ (r : ℝ)^2 := by
  have h := poisson_moments r
  rw [← law] at h
  have hm := mc.aemeasurable (μ := P)
  rw [integral_map hm (f := fun n => (n : ℝ)) Measurable.of_discrete.aestronglyMeasurable,
    integral_map hm (f := fun n => (n : ℝ)^2) Measurable.of_discrete.aestronglyMeasurable] at h
  have hi : Integrable (fun ω => (C ω : ℝ)) P := (h.1.comp_of_map hm).integrable (by norm_num)
  have hj : Integrable (fun ω => (C ω : ℝ)^2) P := (h.1.comp_of_map hm).integrable_sq
  let f := fun ω => (C ω : ℝ)^2 - (C ω : ℝ)
  have hf : 0 ≤ᵐ[P] f := ae_of_all _ fun ω => by
    change (0 : ℝ) ≤ (C ω : ℝ)^2 - (C ω : ℝ)
    by_cases hz : C ω = 0
    · simp [hz]
    have hge : (1:ℝ) ≤ C ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    nlinarith [sq_nonneg ((C ω : ℝ) - 1)]
  have he := mul_meas_ge_le_integral_of_nonneg hf (hj.sub hi) 1
  unfold f at he
  rw [one_mul, integral_sub hj hi, h.2.2, h.2.1, add_sub_cancel_right] at he
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) he
  filter_upwards [ver] with ω hω
  intro ho
  change 1 < mass ω at ho
  rw [hω] at ho
  have hgt : 1 < C ω := by exact_mod_cast ho
  have hge : (2:ℝ) ≤ C ω := by exact_mod_cast Nat.succ_le_of_lt hgt
  change (1:ℝ) ≤ (C ω : ℝ)^2 - (C ω : ℝ)
  nlinarith

variable {L} {T : ℝ≥0}

/-- Quadratic slab errors give a null event on the entire time interval. -/
theorem rare_slab_null (B : Set (ℝ × ℝ)) (mb : MeasurableSet B) (fb : tail L B < ∞)
    (event : ℝ≥0 → Set Ω) (mass : Set (Mark D) → Ω → ℝ≥0∞)
    (bound : ∀ S, MeasurableSet S → intensity L T S ≠ ∞ →
      P.real {ω | 1 < mass S ω} ≤ ((intensity L T).real S)^2)
    (hz : event 0 = ∅) (sub : Monotone event)
    (cov : ∀ ⦃x y⦄, x ≤ y → event y ⊆ event x ∪ {ω | 1 < mass (slab D B x y) ω})
    (t : ℝ≥0) : P (event t) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top P _)).mp
  rw [← measureReal_empty (μ := P), ← hz]
  let c := (Measure.count.real (univ : Set ↥D) * (tail L).real B)^2
  apply Laplace.bisect (L := NNReal.toReal) (f := fun r => P.real (event r))
    NNReal.continuous_coe (fun _ _ h => h) (show 0 ≤ t from bot_le) c
  intro x y _ hxy
  have ms : MeasurableSet (slab D B x y) :=
    MeasurableSet.univ.prod (measurableSet_Ioc.prod mb)
  have fc : Measure.count (univ : Set ↥D) *
      (ENNReal.ofReal ((y:ℝ) - x) * tail L B) < ∞ := by finiteness
  have fs := ((slab_mass L T B x y).trans_lt fc).ne
  rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono (sub hxy))),sub_le_iff_le_add,add_comm]
  refine (measureReal_mono (cov hxy)).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((bound _ ms fs).trans ?_)))
  refine (pow_le_pow_left₀ measureReal_nonneg
    (ENNReal.toReal_mono fc.ne (slab_mass L T B x y)) 2).trans_eq ?_
  simp only [c,measureReal_def,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hxy))]
  ring

variable {A : Ω → Set (Mark D)} (I : Input P (intensity L T) A)
include I

theorem two_points (B : Set (Mark D)) (mb : MeasurableSet B) (fb : intensity L T B ≠ ∞) :
    P.real {ω | 1 < Measure.count (B ∩ A ω)} ≤ ((intensity L T).real B)^2 :=
  poisson_tail (I.meas B mb fb) (I.law B mb fb) (I.version B mb fb)

def collision (A : Ω → Set (Mark D)) (B : Set (ℝ × ℝ)) (t : ℝ≥0) :=
  {ω | ∃ p ∈ A ω, ∃ q ∈ A ω, p ≠ q ∧ p.2.2 ∈ B ∧ q.2.2 ∈ B ∧
    0 < p.2.1 ∧ p.2.1 ≤ t ∧ p.2.1 = q.2.1}

theorem collision_null (B : Set (ℝ × ℝ)) (mb : MeasurableSet B) (fb : tail L B < ∞)
    (t : ℝ≥0) : P (collision A B t) = 0 := by
  have hz : collision A B 0 = ∅ := eq_empty_of_forall_notMem fun _ =>
    fun ⟨_,_,_,_,_,_,_,hp,ht,_⟩ => hp.not_ge ht
  refine rare_slab_null (L := L) (T := T) B mb fb (collision A B)
    (fun S ω => Measure.count (S ∩ A ω)) (two_points I) hz ?_ ?_ t
  · intro x y hxy
    exact fun _ ⟨p,hp,q,hq,hne,hb,hc,h0,hx,he⟩ =>
      ⟨p,hp,q,hq,hne,hb,hc,h0,hx.trans hxy,he⟩
  · intro x y hxy
    rintro ω ⟨p,hp,q,hq,hne,hb,hc,h0,hy,he⟩
    by_cases hx : p.2.1 ≤ x
    · exact Or.inl ⟨p,hp,q,hq,hne,hb,hc,h0,hx,he⟩
    right
    have ht : p.2.1 ∈ Ioc x y := ⟨lt_of_not_ge hx,hy⟩
    have ss : ({p} : Set (Mark D)) ∪ {q} ⊆ slab D B x y ∩ A ω :=
      union_subset (singleton_subset_iff.mpr ⟨⟨mem_univ _,ht,hb⟩,hp⟩)
        (singleton_subset_iff.mpr ⟨⟨mem_univ _,he ▸ ht,hc⟩,hq⟩)
    refine lt_of_lt_of_le ?_ (measure_mono ss)
    rw [measure_union (disjoint_singleton.mpr hne) (measurableSet_singleton _),
      Measure.count_singleton,Measure.count_singleton]
    norm_num

theorem simple : ∀ᵐ ω ∂P, InjOn time (A ω) := by
  let Z : Set (Mark D) := univ ×ˢ {0} ×ˢ univ
  have mz : MeasurableSet Z :=
    MeasurableSet.univ.prod ((measurableSet_singleton _).prod MeasurableSet.univ)
  have hz : intensity L T Z = 0 := by
    unfold Z
    rw [intensity,Measure.prod_prod,Measure.prod_prod,dt_zero]
    simp
  have good (n k : ℕ) := measure_eq_zero_iff_ae_notMem.mp
    (collision_null I _ (measurableSet_spanningSets (tail L) n)
      (measure_spanningSets_lt_top (tail L) n) (k:ℝ≥0))
  filter_upwards [I.avoid mz hz,ae_all_iff.mpr fun n => ae_all_iff.mpr (good n)] with ω h0 h
  intro p hp q hq ht
  have eq : p.2.1 = q.2.1 := NNReal.coe_injective ht
  have pos : 0 < p.2.1 := pos_of_ne_zero fun he => h0 hp ⟨mem_univ _,he,mem_univ _⟩
  obtain ⟨k,hk⟩ := exists_nat_gt p.2.1
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show p.2.2 ∈ ⋃ n, spanningSets (tail L) n by
    rw [iUnion_spanningSets]; exact mem_univ _)
  obtain ⟨m,hm⟩ := mem_iUnion.mp (show q.2.2 ∈ ⋃ n, spanningSets (tail L) n by
    rw [iUnion_spanningSets]; exact mem_univ _)
  by_contra ne
  exact h (max n m) k ⟨p,hp,q,hq,ne,monotone_spanningSets _ (le_max_left n m) hn,
    monotone_spanningSets _ (le_max_right n m) hm,pos,hk.le,eq⟩

end Unified.Theory14.Dual
