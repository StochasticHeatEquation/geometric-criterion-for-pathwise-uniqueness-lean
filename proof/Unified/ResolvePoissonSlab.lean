import Unified.ResolvePoissonBase

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable.Laplace

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F)

def before (t : ℝ≥0) := {p : Point | p.1 ≤ t}
theorem before_meas (t : ℝ≥0) : MeasurableSet (before t) :=
  measurableSet_le measurable_fst measurable_const

def area (a : Index) (g : Ω × Point → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∫ p in before t, psi (g (ω,p)) ∂intensity a

def density (a : Index) (g : Ω × Point → ℝ) (I : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  Real.exp (-I t ω - area a g t ω)

theorem area_adapted (h : MarkedPredictable F g) (a : Index) (t : ℝ≥0) :
    Measurable[F t] (area a g t) := by
  let : MeasurableSpace Ω := F t
  let c (p : Ω × Point) : Iic t := ⟨min p.2.1 t, min_le_right p.2.1 t⟩
  have hc : Measurable c := (measurable_snd.fst.min measurable_const).subtype_mk
  have hm : Measurable (fun p : Ω × Point => g (p.1,min p.2.1 t,p.2.2)) := by
    have hu := (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      (hc.prodMk measurable_fst)
    unfold MarkedPredictable at h
    have hcomp := Measurable.comp h (hu.prodMk measurable_snd.snd)
    exact hcomp
  have hc' : Measurable psi := by unfold psi; fun_prop
  convert ((hc'.comp hm).stronglyMeasurable.integral_prod_right'
    (ν := (intensity a).restrict (before t))).measurable using 1
  ext ω
  apply setIntegral_congr_fun (before_meas t)
  intro p hp
  simp [min_eq_left (show p.1 ≤ t from hp)]

theorem jump_window (h : SimpleWindow a F g) (hn : ∀ z, 0 ≤ g z) :
    SimpleWindow a F (jump ∘ g) := by
  obtain ⟨A,hA⟩ := h.support
  have hc : Measurable jump := by unfold jump; fun_prop
  refine ⟨hc.comp h.pred,⟨1,?_⟩,A,fun z hz => by simp [hA z hz]⟩
  intro z
  rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (jump_nonneg (hn _))]
  exact jump_le _

theorem cut {N : Measure Point} (A : Window a) (S : Set Point)
    {f : Point → ℝ} (hs : ∀ p, p ∉ A.carrier → f p = 0) :
    (∫ p in S, f p ∂N) = ∫ p in A.carrier ∩ S, f p ∂N := by
  rw [← Measure.restrict_restrict A.measurable,
    setIntegral_eq_integral_of_forall_compl_eq_zero hs]

theorem jump_bound {N : Measure Point} {S : Set Point} (hm : MeasurableSet S)
    (hf : N S ≠ ∞) {f : Point → ℝ} (hi : Integrable (fun p => jump (f p)) N) :
    (∫ p in S, jump (f p) ∂N) ≤ N.real S := by
  simpa [setIntegral_const] using setIntegral_mono_on hi.integrableOn
    (integrableOn_const hf) hm (fun p _ => jump_le (f p))

theorem section_int (h : SimpleWindow a F g) (ω : Ω) :
    Integrable (fun p => g (ω,p)) (intensity a) := by
  obtain ⟨A,hA⟩ := h.support
  exact MarkedPRM.finite_section A h.pred h.bounded.choose_spec hA ω A.finite

theorem density_value (h : SimpleWindow a F g) (hn : ∀ z, 0 ≤ g z) (t : ℝ≥0) (ω : Ω) :
    density a g (D.value g) t ω =
      Real.exp (-(∫ p in before t, g (ω,p) ∂D.N ω) +
        ∫ p in before t, jump (g (ω,p)) ∂intensity a) := by
  have he : area a g t ω = (∫ p in before t, g (ω,p) ∂intensity a) -
      ∫ p in before t, jump (g (ω,p)) ∂intensity a := by
    have hh : Integrable (fun p => jump (g (ω,p))) (intensity a) :=
      section_int (jump_window h hn) ω
    rw [← integral_sub (section_int h ω).integrableOn hh.integrableOn]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by unfold psi jump; ring
  rw [density,he]
  congr 1
  unfold MarkedPRM.value raw before
  ring

theorem density_bound (h : SimpleWindow a F g) (hn : ∀ z, 0 ≤ g z)
    {A : Window a} (hA : ∀ z, z.2 ∉ A.carrier → g z = 0) (t : ℝ≥0) (ω : Ω) :
    ‖density a g (D.value g) t ω‖ ≤ Real.exp ((intensity a).real A.carrier) := by
  rw [density_value D h hn,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  have hs : ∀ p, p ∉ A.carrier → jump (g (ω,p)) = 0 :=
    fun p hp => by simp [hA (ω,p) hp]
  rw [cut A _ hs]
  apply le_trans (neg_add_le_iff_le_add.mpr (le_add_of_nonneg_left
    (integral_nonneg (fun p => hn (ω,p)))))
  exact (jump_bound (A.measurable.inter (before_meas _))
    (ne_top_of_le_ne_top A.finite (measure_mono inter_subset_left))
    (f := fun p => g (ω,p)) (section_int (jump_window h hn) ω)).trans
      (measureReal_mono inter_subset_left A.finite)

def slab (A : Window a) (s t : ℝ≥0) :=
  A.take (before t \ before s) ((before_meas t).diff (before_meas s))

theorem diff {N : Measure Point} {f : Point → ℝ} (hf : Integrable f N)
    {A : Window a} (ha : ∀ p, p ∉ A.carrier → f p = 0) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ p in before t, f p ∂N) - (∫ p in before s, f p ∂N) =
    ∫ p in (slab A s t).carrier, f p ∂N := by
  rw [← setIntegral_sdiff (before_meas s) hf.integrableOn (fun _ hp => le_trans hp hst)]
  exact cut A _ ha

def err (M d n : ℝ) := Real.exp M * (n^2 - n + Real.exp M * d^2 + n*d)

theorem local_error (h : SimpleWindow a F g) (hn : ∀ z, 0 ≤ g z)
    {A : Window a} (hA : ∀ z, z.2 ∉ A.carrier → g z = 0) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, |density a g (D.value g) t ω - density a g (D.value g) s ω +
      density a g (D.value g) s ω * (D.value (jump ∘ g) t ω - D.value (jump ∘ g) s ω)| ≤
      err ((intensity a).real A.carrier) ((intensity a).real (slab A s t).carrier)
        (D.count (slab A s t) ω) := by
  let S := slab A s t
  have hj := jump_window h hn
  filter_upwards [D.unit_atoms,D.version S,MarkedPRM.CountProof.N_fin D A] with ω hu hv hf
  let f := fun p => g (ω,p)
  let j := fun p => jump (f p)
  have hjA : ∀ z, z.2 ∉ A.carrier → (jump ∘ g) z = 0 := fun z hz => by simp [hA z hz]
  have hfj : ∀ p, p ∉ A.carrier → j p = 0 := fun p => hjA (ω,p)
  have hfn : Integrable f (D.N ω) := MarkedPRM.finite_section A h.pred h.bounded.choose_spec hA ω hf
  have hjn : Integrable j (D.N ω) := MarkedPRM.finite_section A hj.pred hj.bounded.choose_spec hjA ω hf
  have hjv : Integrable j (intensity a) := section_int hj ω
  let w := ∫ p in S.carrier, j p ∂intensity a
  let x := ∫ p in S.carrier, f p ∂D.N ω
  have hZ : density a g (D.value g) t ω = density a g (D.value g) s ω * Real.exp (-x+w) := by
    rw [density_value D h hn,density_value D h hn,← Real.exp_add]
    congr 1
    have e1 := diff hfn (A := A) (fun p => hA (ω,p)) hst
    have e2 := diff hjv (A := A) hfj hst
    change (∫ p in before t, f p ∂D.N ω) - _ = x at e1
    change (∫ p in before t, j p ∂intensity a) - _ = w at e2
    change -(∫ p in before t, f p ∂D.N ω) + (∫ p in before t, j p ∂intensity a) =
      (-(∫ p in before s, f p ∂D.N ω) + ∫ p in before s, j p ∂intensity a) + _
    linarith
  have hV : D.value (jump ∘ g) t ω - D.value (jump ∘ g) s ω =
      (∫ p in S.carrier, j p ∂D.N ω) - w := by
    change ((∫ p in before t, j p ∂D.N ω) - ∫ p in before t, j p ∂intensity a) -
      ((∫ p in before s, j p ∂D.N ω) - ∫ p in before s, j p ∂intensity a) = _
    rw [sub_sub_sub_comm,diff hjn (A := A) hfj hst,diff hjv (A := A) hfj hst]
  have hw : 0 ≤ w := integral_nonneg (fun p => jump_nonneg (hn (ω,p)))
  have hd : w ≤ (intensity a).real S.carrier := jump_bound S.measurable S.finite (f := f) hjv
  have hM : (intensity a).real S.carrier ≤ (intensity a).real A.carrier :=
    measureReal_mono inter_subset_left A.finite
  have hh := slab_estimate S.measurable hu hv (f := f) (fun p => hn (ω,p)) hjn hw hd hM
  rw [hZ,hV,show ∀ z y : ℝ, z * Real.exp (-x+w) - z + z*(y-w) =
    z*(Real.exp (-x+w)-1+y-w) from fun z y => by ring,abs_mul]
  exact mul_le_mul (by simpa only [Real.norm_eq_abs] using density_bound D h hn hA s ω)
    hh (abs_nonneg _) (Real.exp_pos _).le

end Unified.Stable.Laplace
