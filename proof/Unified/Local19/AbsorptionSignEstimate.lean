import Unified.Local19.AbsorptionSignSource
import Unified.Theory06.VagueTransform
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section
open MeasureTheory Set Filter Unified.Theory06.Vague
open scoped Topology ENNReal
namespace Unified.Local19.AbsorptionSign

abbrev Test := BoundedContinuousFunction ℝ ℝ
def profile (γ : ℝ) (f : Test) (g : ℝ → ℝ) (p : Plane) :=
  transform γ (fun x => p.1 * f x) g p.2
def sink (γ : ℝ) (f : Test) (U : Source) (p : Plane) := f p.2 * U p ^ γ
def mild (δ γ : ℝ) (f : Test) (g : ℝ → ℝ) (U : Source) (p : Plane) :=
  K (δ*p.1) g p.2 - convolution δ (sink γ f U) p.1 p.2
def remainder (δ γ : ℝ) (f : Test) (g : ℝ → ℝ) (η : Source) : Source :=
  η + mild δ γ f g (profile γ f g) - profile γ f g
def atOne (I : Set ℝ) (a : Source) := ∫ x in I, |a (1,x)|
abbrev rect (J : Set ℝ) := (volume.restrict T).prod (volume.restrict J)
def avg (J : Set ℝ) (a : Source) := ∫ p, |a p| ∂rect J

/-- The terminal equation is separate from the almost-everywhere time
identity. All uses of the initial heat operator are at positive times. -/
structure Duhamel (δ γ : ℝ) (f : Test) (g : ℝ → ℝ) (U η : Source) : Prop where
  ig : Integrable g
  ng : ∀ᵐ x ∂volume, 0 ≤ g x
  nu : ∀ᵐ t ∂volume.restrict T, ∀ᵐ x ∂volume, 0 ≤ U (t,x)
  source : Integrable (sink γ f U) slab
  eq : ∀ᵐ t ∂volume.restrict T, ∀ᵐ x ∂volume, U (t,x) = mild δ γ f g U (t,x) + η (t,x)
  terminal : ∀ᵐ x ∂volume, U (1,x) = mild δ γ f g U (1,x) + η (1,x)

variable {γ δ : ℝ} {f : Test} {g : ℝ → ℝ} {U η : Source} {I J : Set ℝ}

theorem profile_bound (hγ : γ ∈ Ioo (0:ℝ) 1) (hf : ∀ x, 0 ≤ f x)
    {x t : ℝ} (ht : t ∈ T) (hx : 0 ≤ g x) :
    0 ≤ profile γ f g (t,x) ∧ profile γ f g (t,x) ≤ g x :=
  absorb_le (sub_pos.mpr hγ.2)
    (mul_nonneg (sub_nonneg.mpr hγ.2.le) (mul_nonneg ht.1.le (hf _))) hx

theorem profile_int [IsFiniteMeasure (volume.restrict J)] (hγ : γ ∈ Ioo (0:ℝ) 1)
    (hf : ∀ x, 0 ≤ f x) (hJ : MeasurableSet J) (supp : ∀ x ∉ J, f x = 0)
    (ig : Integrable g) (ng : ∀ᵐ x ∂volume, 0 ≤ g x) :
    Integrable (sink γ f (profile γ f g)) slab := by
  have j : Integrable (fun p : Plane => g p.2) slab := ig.comp_snd _
  have k : Integrable (J.indicator fun _ => (1:ℝ)) volume :=
    (integrable_indicator_iff hJ).mpr (integrable_const _)
  have m : AEStronglyMeasurable (sink γ f (profile γ f g)) slab := by
    have a : AEMeasurable (fun p : Plane => f p.2) slab :=
      (f.continuous.measurable.comp measurable_snd).aemeasurable
    have b := j.aestronglyMeasurable.aemeasurable
    exact (a.mul ((((b.pow_const (1-γ)).sub (aemeasurable_const.mul
      (measurable_fst.aemeasurable.mul a))).sup aemeasurable_const).pow_const
        (1-γ)⁻¹ |>.pow_const γ)).aestronglyMeasurable
  refine (((k.comp_snd (volume.restrict T)).add j).const_mul ‖f‖).mono' m ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ng,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (show MeasurableSet T from
      measurableSet_Ioc))] with p hp ht
  obtain ⟨n,b⟩ := profile_bound hγ hf ht hp
  change ‖f p.2 * profile γ f g p ^ γ‖ ≤ ‖f‖ * (J.indicator (fun _ => (1:ℝ)) p.2 + g p.2)
  by_cases h : p.2 ∈ J
  · rw [indicator_of_mem h,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg n _)]
    refine mul_le_mul (f.norm_coe_le_norm p.2) ?_ (Real.rpow_nonneg n _) (norm_nonneg _)
    rcases le_total (profile γ f g p) 1 with u|u
    · exact (Real.rpow_le_one n u hγ.1.le).trans (le_add_of_nonneg_right hp)
    · exact (Real.rpow_le_rpow_of_exponent_le u hγ.2.le).trans (by
        rw [Real.rpow_one]; exact b.trans (le_add_of_nonneg_left zero_le_one))
  · rw [supp _ h,zero_mul,norm_zero,indicator_of_notMem h,zero_add]
    exact mul_nonneg (norm_nonneg _) hp

theorem sign_power {w d u z : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) (hu : 0 ≤ u)
    (hz : 0 ≤ z) (e : w = u - z - d) :
    sgn w * (z ^ γ - u ^ γ) ≤ |d| ^ γ := by
  unfold sgn
  split_ifs with h k
  · rw [one_mul,sub_le_iff_le_add']
    exact (Real.rpow_le_rpow hz (show z ≤ u + |d| by linarith [neg_le_abs d])
      hγ.1.le).trans (Real.rpow_add_le_add_rpow hu (abs_nonneg _) hγ.1.le hγ.2.le)
  · rw [neg_one_mul,neg_sub,sub_le_iff_le_add']
    exact (Real.rpow_le_rpow hu (show u ≤ z + |d| by linarith [le_abs_self d])
      hγ.1.le).trans (Real.rpow_add_le_add_rpow hz (abs_nonneg _) hγ.1.le hγ.2.le)
  · rw [zero_mul]
    exact Real.rpow_nonneg (abs_nonneg _) _

section
variable {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω}

private theorem power_mem {f : Ω → ℝ} {u : ℝ} (i : Integrable f p)
    (n : ∀ x, 0 ≤ f x) (hu : 0 < u) :
    MemLp (fun x => f x ^ u) (ENNReal.ofReal u⁻¹) p := by
  have a := (memLp_one_iff_integrable.mpr i).norm_rpow_div
    (q := ENNReal.ofReal u) (.inl one_ne_zero) ENNReal.ofReal_ne_top
  simp only [Real.norm_of_nonneg (n _),ENNReal.toReal_ofReal hu.le,one_div] at a
  rw [ENNReal.ofReal_inv_of_pos hu]
  exact a

private theorem mixed {f g : Ω → ℝ} {u v : ℝ}
    (i : Integrable f p) (j : Integrable g p)
    (n : ∀ x, 0 ≤ f x) (s : ∀ x, 0 ≤ g x)
    (hu : 0 < u) (hv : 0 < v) (uv : u + v = 1) :
    (∫ x, f x ^ u * g x ^ v ∂p) ≤ (∫ x, f x ∂p)^u * (∫ x, g x ∂p)^v := by
  have pq : Real.HolderConjugate u⁻¹ v⁻¹ := Real.holderConjugate_iff.mpr
    ⟨(one_lt_inv₀ hu).mpr (by linarith), by rw [inv_inv,inv_inv,uv]⟩
  have a := integral_mul_le_Lp_mul_Lq_of_nonneg pq
    (ae_of_all _ fun x => Real.rpow_nonneg (n x) u)
    (ae_of_all _ fun x => Real.rpow_nonneg (s x) v)
    (power_mem i n hu) (power_mem j s hv)
  simpa only [← Real.rpow_mul (n _),← Real.rpow_mul (s _),mul_inv_cancel₀ hu.ne',
    mul_inv_cancel₀ hv.ne',Real.rpow_one,one_div,inv_inv] using a


theorem power_mean [IsFiniteMeasure p] {f : Ω → ℝ} (i : Integrable f p)
    (n : ∀ x, 0 ≤ f x) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    Integrable (fun x => f x ^ γ) p ∧
    (∫ x, f x ^ γ ∂p) ≤ (∫ x, f x ∂p)^γ * p.real univ ^ (1-γ) := by
  refine ⟨(power_mem i n hγ.1).integrable (ENNReal.one_le_ofReal.mpr
    (one_le_inv₀ hγ.1 |>.mpr hγ.2.le)),?_⟩
  have a := mixed i (integrable_const (1:ℝ)) n (fun _ => zero_le_one)
    hγ.1 (sub_pos.mpr hγ.2) (by ring)
  simpa only [Real.one_rpow,mul_one,integral_const,smul_eq_mul] using a
end

theorem rect_size (J : Set ℝ) : (rect J).real univ = volume.real J := by
  rw [rect,← univ_prod_univ,measureReal_prod_prod,measureReal_restrict_apply_univ,
    measureReal_restrict_apply_univ,T,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_mul]

theorem error_eq (hd : 0 < δ) (equ : Duhamel δ γ f g U η)
    (iz : Integrable (sink γ f (profile γ f g)) slab)
    {t : ℝ} (ht : t ∈ T) (u : ∀ᵐ x ∂volume, U (t,x) = mild δ γ f g U (t,x) + η (t,x)) :
    ∀ᵐ x ∂volume, convolution δ (sink γ f (profile γ f g) - sink γ f U) t x =
      U (t,x) - profile γ f g (t,x) - remainder δ γ f g η (t,x) := by
  filter_upwards [convolution_sub hd iz equ.source ht,u] with x v w
  rw [v,w]
  simp only [mild,remainder,Pi.sub_apply,Pi.add_apply]
  ring

theorem path [IsFiniteMeasure (volume.restrict J)] (hd : 0 < δ)
    (hγ : γ ∈ Ioo (0:ℝ) 1) (hf : ∀ x, 0 ≤ f x) (hJ : MeasurableSet J)
    (supp : ∀ x ∉ J, f x = 0) (equ : Duhamel δ γ f g U η)
    (i1 : IntegrableOn (row (remainder δ γ f g η) 1) I)
    (ij : Integrable (remainder δ γ f g η) (rect J)) :
    atOne I (U - profile γ f g) ≤ atOne I (remainder δ γ f g η) +
      ‖f‖ * volume.real J ^ (1-γ) * avg J (remainder δ γ f g η) ^ γ := by
  let z := profile γ f g
  let d := remainder δ γ f g η
  let a := sink γ f z - sink γ f U
  have iz := profile_int hγ hf hJ supp equ.ig equ.ng
  obtain ⟨iw,ip,b⟩ := heat_convolution_sign hd (show Integrable a slab from iz.sub equ.source)
  have h : atOne I (U-z) ≤ atOne I d + N (convolution δ a 1) := by
    have m := setIntegral_le_integral (s:=I) iw.abs (ae_of_all _ fun _ => abs_nonneg _)
    refine le_trans ?_ (add_le_add (le_refl (atOne I d)) m)
    unfold atOne
    change IntegrableOn (fun x => d (1,x)) I at i1
    rw [← integral_add i1.abs iw.abs.integrableOn]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (i1.abs.add iw.abs.integrableOn)
    filter_upwards [ae_restrict_of_ae (error_eq hd equ iz ⟨zero_lt_one,le_rfl⟩ equ.terminal)]
      with x ex
    change |U (1,x)-z (1,x)| ≤ |d (1,x)| + |convolution δ a 1 x|
    change convolution δ a 1 x = U (1,x)-z (1,x)-d (1,x) at ex
    rw [ex]
    have h' := abs_add_le (d (1,x)) (U (1,x)-z (1,x)-d (1,x))
    rwa [show d (1,x)+(U (1,x)-z (1,x)-d (1,x))=U (1,x)-z (1,x) by ring] at h'
  refine h.trans (add_le_add le_rfl (b.trans ?_))
  have pp : Integrable (pairing δ a) (rect J) := by
    rw [rect,Measure.prod_restrict]
    exact ip.mono_measure (by
      rw [slab,Measure.restrict_prod_eq_prod_univ]
      exact Measure.restrict_mono (Set.prod_mono Subset.rfl (subset_univ J)) le_rfl)
  have e : (∫ p, pairing δ a p ∂slab) = ∫ p, pairing δ a p ∂rect J := by
    rw [rect,Measure.prod_restrict,← setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ:=slab) (s:=(univ : Set ℝ) ×ˢ J) (f:=pairing δ a) (by
        intro p hp
        have w : p.2 ∉ J := fun hw => hp ⟨mem_univ _,hw⟩
        simp [pairing,a,sink,supp _ w])]
    rw [slab,Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict
      (MeasurableSet.univ.prod hJ)]
    rw [prod_inter_prod,univ_inter,inter_univ]
  obtain ⟨im,hm⟩ := power_mean ij.abs (fun _ => abs_nonneg _) hγ
  rw [rect_size] at hm
  rw [e]
  calc
    _ ≤ ∫ p, ‖f‖ * |d p| ^ γ ∂rect J := by
      rw [integral_prod _ pp,integral_prod _ (im.const_mul ‖f‖)]
      refine integral_mono_ae pp.integral_prod_left (im.const_mul ‖f‖).integral_prod_left ?_
      filter_upwards [equ.eq,equ.nu,ae_restrict_mem measurableSet_Ioc,pp.prod_right_ae,
        (im.const_mul ‖f‖).prod_right_ae] with t eq nu ht i k
      refine integral_mono_ae i k ?_
      filter_upwards [ae_restrict_of_ae (error_eq hd equ iz ht eq),ae_restrict_of_ae nu,
        ae_restrict_of_ae equ.ng] with x ex nx gx
      have c := sign_power hγ nx (profile_bound hγ hf ht gx).1 ex
      change sgn (convolution δ a t x) * (f x * z (t,x)^γ - f x * U (t,x)^γ) ≤ _
      rw [← mul_sub,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left c (hf x)).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (f.norm_coe_le_norm x))
          (Real.rpow_nonneg (abs_nonneg _) _))
    _ = ‖f‖ * (∫ p, |d p| ^ γ ∂rect J) := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hm (norm_nonneg f)).trans_eq (by unfold avg; ring)

end Unified.Local19.AbsorptionSign

namespace Unified.Local19
open AbsorptionSign

theorem d_absorption_sign_estimate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ δ : ℝ} {f : AbsorptionSign.Test} {g : Ω → ℝ → ℝ}
    {U η : Ω → Source} {I J : Set ℝ} [IsFiniteMeasure (volume.restrict J)]
    (hd : 0 < δ) (hγ : γ ∈ Ioo (0:ℝ) 1) (hf : ∀ x, 0 ≤ f x) (hJ : MeasurableSet J)
    (supp : ∀ x ∉ J, f x = 0)
    (equ : ∀ᵐ ω ∂P, Duhamel δ γ f (g ω) (U ω) (η ω))
    (i1 : ∀ᵐ ω ∂P, IntegrableOn (row (remainder δ γ f (g ω) (η ω)) 1) I)
    (ij : ∀ᵐ ω ∂P, Integrable (remainder δ γ f (g ω) (η ω)) (rect J))
    (e1 : Integrable (fun ω => atOne I (remainder δ γ f (g ω) (η ω))) P)
    (ej : Integrable (fun ω => avg J (remainder δ γ f (g ω) (η ω))) P) :
    (∫ ω, atOne I (U ω - profile γ f (g ω)) ∂P) ≤
      (∫ ω, atOne I (remainder δ γ f (g ω) (η ω)) ∂P) +
      ‖f‖ * volume.real J ^ (1-γ) *
        (∫ ω, avg J (remainder δ γ f (g ω) (η ω)) ∂P) ^ γ := by
  obtain ⟨m,b⟩ := power_mean ej (fun _ => integral_nonneg fun _ => abs_nonneg _) hγ
  rw [probReal_univ,Real.one_rpow,mul_one] at b
  let C := ‖f‖ * volume.real J ^ (1-γ)
  have c : 0 ≤ C := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg measureReal_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b c))
  rw [← integral_const_mul,← integral_add e1 (m.const_mul C)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => abs_nonneg _)
    (e1.add (m.const_mul C)) ?_
  filter_upwards [equ,i1,ij] with ω h u v
  exact AbsorptionSign.path hd hγ hf hJ supp h u v


/-- The two right-hand integrability hypotheses suffice for a genuine terminal
L¹ random variable. Only the measurable endpoint sections of the fields enter. -/
theorem d_absorption_terminal_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ δ : ℝ} {f : AbsorptionSign.Test} {g : Ω → ℝ → ℝ}
    {U η : Ω → Source} {I J : Set ℝ} [IsFiniteMeasure (volume.restrict J)]
    (hd : 0 < δ) (hγ : γ ∈ Ioo (0:ℝ) 1) (hf : ∀ x, 0 ≤ f x) (hJ : MeasurableSet J)
    (supp : ∀ x ∉ J, f x = 0)
    (equ : ∀ᵐ ω ∂P, Duhamel δ γ f (g ω) (U ω) (η ω))
    (i1 : ∀ᵐ ω ∂P, IntegrableOn (row (remainder δ γ f (g ω) (η ω)) 1) I)
    (ij : ∀ᵐ ω ∂P, Integrable (remainder δ γ f (g ω) (η ω)) (rect J))
    (e1 : Integrable (fun ω => atOne I (remainder δ γ f (g ω) (η ω))) P)
    (ej : Integrable (fun ω => avg J (remainder δ γ f (g ω) (η ω))) P)
    (mg : Measurable (Function.uncurry g))
    (mu : Measurable (fun p : Ω × ℝ => U p.1 (1,p.2))) :
    (∀ᵐ ω ∂P, IntegrableOn (row (U ω - profile γ f (g ω)) 1) I) ∧
    Integrable (fun ω => atOne I (U ω - profile γ f (g ω))) P := by
  constructor
  · filter_upwards [equ,i1] with ω h i
    have iz := profile_int hγ hf hJ supp h.ig h.ng
    have iw := (heat_convolution_sign hd (iz.sub h.source)).1
    refine (i.add iw.integrableOn).congr ?_
    filter_upwards [ae_restrict_of_ae (error_eq hd h iz ⟨zero_lt_one,le_rfl⟩ h.terminal)]
      with x hx
    exact (congrArg (remainder δ γ f (g ω) (η ω) (1,x) + ·) hx).trans (by
      rw [add_comm,sub_add_cancel]; rfl)
  · have m : Measurable (fun p : Ω × ℝ => profile γ f (g p.1) (1,p.2)) := by
      have a : Measurable (fun p : Ω × ℝ => f p.2) := f.continuous.measurable.comp measurable_snd
      exact (((mg.pow_const (1-γ)).sub (measurable_const.mul
        (measurable_const.mul a))).sup measurable_const).pow_const _
    have p := (power_mean ej (fun _ => integral_nonneg fun _ => abs_nonneg _) hγ).1
    refine (e1.add (p.const_mul (‖f‖ * volume.real J ^ (1-γ)))).mono_nonneg
      ((mu.sub m).norm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict I)).aestronglyMeasurable
      (ae_of_all _ fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [equ,i1,ij] with ω h u v
    exact AbsorptionSign.path hd hγ hf hJ supp h u v

theorem d_absorption_uniform {ι : Type*} {α : ι → Type*} {l : Filter ι}
    {γ C : ℝ} {E D R : (i : ι) → α i → ℝ} (hγ : 0 < γ) (hc : 0 ≤ C)
    (hn : ∀ i j, 0 ≤ E i j ∧ 0 ≤ R i j)
    (bound : ∀ i j, E i j ≤ D i j + C * R i j ^ γ)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ j, D i j ≤ ε)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ j, R i j ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ j, |E i j| < ε := by
  intro ε he
  have c : Continuous (fun x : ℝ => x + C * x ^ γ) :=
    continuous_id.add (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hγ.le)))
  have a : (0:ℝ) + C * (0:ℝ) ^ γ < ε := by simpa [Real.zero_rpow hγ.ne'] using he
  obtain ⟨x,xp,hx⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    ((c.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (gt_mem_nhds a))).exists
  filter_upwards [hd x xp,hr x xp] with i u v
  intro j
  rw [abs_of_nonneg (hn i j).1]
  exact (bound i j).trans_lt ((add_le_add (u j) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hn i j).2 (v j) hγ.le) hc)).trans_lt hx)

/-- Uniformity allows both the family of data and the perturbations to depend
on the scale. In particular no modulus of time continuity of η occurs. -/
theorem d_absorption_family {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} {α : ι → Type*} {l : Filter ι}
    {γ : ℝ} {δ : ι → ℝ} {f : AbsorptionSign.Test}
    {g : (i : ι) → α i → Ω → ℝ → ℝ} {U η : (i : ι) → α i → Ω → Source}
    {I J : Set ℝ} [IsFiniteMeasure (volume.restrict J)]
    (hd : ∀ i, 0 < δ i) (hγ : γ ∈ Ioo (0:ℝ) 1) (hf : ∀ x, 0 ≤ f x)
    (hJ : MeasurableSet J) (supp : ∀ x ∉ J, f x = 0)
    (equ : ∀ i j, ∀ᵐ ω ∂P, Duhamel (δ i) γ f (g i j ω) (U i j ω) (η i j ω))
    (i1 : ∀ i j, ∀ᵐ ω ∂P, IntegrableOn (row (remainder (δ i) γ f (g i j ω) (η i j ω)) 1) I)
    (ij : ∀ i j, ∀ᵐ ω ∂P, Integrable (remainder (δ i) γ f (g i j ω) (η i j ω)) (rect J))
    (e1 : ∀ i j, Integrable (fun ω => atOne I (remainder (δ i) γ f (g i j ω) (η i j ω))) P)
    (ej : ∀ i j, Integrable (fun ω => avg J (remainder (δ i) γ f (g i j ω) (η i j ω))) P)
    (small1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ j,
      (∫ ω, atOne I (remainder (δ i) γ f (g i j ω) (η i j ω)) ∂P) ≤ ε)
    (smallJ : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ j,
      (∫ ω, avg J (remainder (δ i) γ f (g i j ω) (η i j ω)) ∂P) ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ j,
      |∫ ω, atOne I (U i j ω - profile γ f (g i j ω)) ∂P| < ε := by
  refine d_absorption_uniform (α:=α)
    (E:=fun i j => ∫ ω, atOne I (U i j ω - profile γ f (g i j ω)) ∂P)
    (D:=fun i j => ∫ ω, atOne I (remainder (δ i) γ f (g i j ω) (η i j ω)) ∂P)
    (R:=fun i j => ∫ ω, avg J (remainder (δ i) γ f (g i j ω) (η i j ω)) ∂P)
    (C:=‖f‖ * volume.real J ^ (1-γ)) hγ.1
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg measureReal_nonneg _))
    (fun _ _ => ⟨integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _,
      integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _⟩)
    (fun i j => d_absorption_sign_estimate (hd i) hγ hf hJ supp (equ i j)
      (i1 i j) (ij i j) (e1 i j) (ej i j)) small1 smallJ

end Unified.Local19
