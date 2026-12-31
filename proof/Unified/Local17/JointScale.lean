import Unified.Local17.PhysicalHalf

/-! Joint time/state measurability and the kernel semigroup on the actual
zoomed state space. The scaling input is NormalizedHit.zoomKernel. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {K : Law} {k : ℝ}

def jointLaw (K : Law) : Prop :=
  Measurable (fun p : ℝ≥0 × FM => K p.1 p.2)

theorem scale_meas (k : ℝ) : Measurable (fun p : ℝ × FM => focus p.1 k 0 p.2) := by
  let g := fun p : ℝ × ℝ => (p.1-0)/Real.sqrt p.2
  have mg : Measurable g := by unfold g; fun_prop
  let d := fun t : ℝ => (⟨Measure.dirac t,inferInstance⟩ : FM)
  have md : Measurable d := Measure.measurable_dirac.subtype_mk
  have joint := FiniteMeasure.measurable_fun_prod.comp
    ((measurable_snd (α := ℝ) (β := FM)).prodMk (md.comp measurable_fst))
  have e (p : ℝ × FM) : (focus p.1 k 0 p.2 : Measure ℝ) =
      ENNReal.ofReal (p.1 ^ (-k-1/2)) • ((p.2 : Measure ℝ).prod (d p.1)).map g := by
    simp only [d, Measure.prod_dirac]
    rw [Measure.map_map mg (by fun_prop)]
    rfl
  have z : Measurable (fun p : ℝ × FM => (focus p.1 k 0 p.2 : Measure ℝ)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp_rw [e, smul_apply, smul_eq_mul]
    exact (measurable_fst.pow_const (-k-1/2)).ennreal_ofReal.mul
      ((Measure.measurable_coe hA).comp ((Measure.measurable_map g mg).comp joint))
  exact z.subtype_mk

theorem orbit_joint [∀ t, IsMarkovKernel (K t)] (hk : jointLaw K)
    {Φ : FM → ℝ} (mf : Measurable Φ) (k : ℝ) :
    Measurable (fun p : ℝ × FM => act (full K k (Real.exp (-max p.1 0))) Φ p.2) := by
  let s (p : ℝ × FM) := Real.exp (-max p.1 0)
  have ms : Measurable s := by unfold s; fun_prop
  let κ : Kernel (ℝ × FM) FM :=
    ⟨fun p => K (1 - s p).toNNReal p.2,
      hk.comp (((measurable_const.sub ms).real_toNNReal).prodMk measurable_snd)⟩
  let _ : IsMarkovKernel κ := ⟨fun p => inferInstanceAs
    (IsProbabilityMeasure (K (1-s p).toNNReal p.2))⟩
  have e : Measurable (Function.uncurry
      (fun (p : ℝ × FM) (ν : FM) => Φ (focus (s p) k 0 ν))) :=
    mf.comp ((scale_meas k).comp ((ms.comp measurable_fst).prodMk measurable_snd))
  simp_rw [full_read mf]
  exact (e.stronglyMeasurable.integral_kernel_prod_right (κ := κ)).measurable

def scaling (K : Law) (k : ℝ) : Prop :=
  ∀ s t x : ℝ, 0 < s → 0 ≤ t → t ≤ s → ∀ μ : FM,
    (K t.toNNReal μ).map (focus s k x) = K (t/s).toNNReal (focus s k x μ)

theorem focus_mul {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (k : ℝ) (ν : FM) :
    focus s k 0 (focus c k 0 ν) = focus (c*s) k 0 ν := by
  let f := fun z : ℝ => (z-0)/Real.sqrt c
  let g := fun z : ℝ => (z-0)/Real.sqrt s
  have mf : Measurable f := by unfold f; fun_prop
  have mg : Measurable g := by unfold g; fun_prop
  have e : g ∘ f = fun z => (z-0)/Real.sqrt (c*s) := by
    funext z
    simp only [Function.comp_apply,g,f,sub_zero,Real.sqrt_mul hc.le]
    field_simp
  apply Subtype.ext
  change ENNReal.ofReal (s^(-k-1/2)) •
      (ENNReal.ofReal (c^(-k-1/2)) • (ν : Measure ℝ).map f).map g = _
  rw [Measure.map_smul _ mg.aemeasurable, Measure.map_map mg mf, e, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hs.le hc.le, mul_comm s c]
  rfl

theorem scale_law (z : scaling K k)
    (ck : ∀ t u, K u ∘ₖ K t = K (t+u)) : scaleLaw K k := by
  intro c hc s hs
  let u := c * (1-s)
  have up := mul_nonneg hc.1.le (sub_nonneg.mpr hs.2)
  have uc : u ≤ c := mul_le_of_le_one_right hc.1.le (sub_le_self _ hs.1.le)
  have t : (1-c).toNNReal + u.toNNReal = (1-c*s).toNNReal := by
    rw [← Real.toNNReal_add (sub_nonneg.mpr hc.2) up]
    congr 1
    ring
  have a (ν : FM) : full K k s (focus c k 0 ν) =
      (K u.toNNReal ν).map (focus (c*s) k 0) := by
    have e := z c u 0 hc.1 up uc ν
    rw [show u/c = 1-s from mul_div_cancel_left₀ _ hc.1.ne'] at e
    rw [full, Kernel.map_apply _ (focus_meas _ _ _), ← e,
      Measure.map_map (focus_meas _ _ _) (focus_meas _ _ _)]
    congr 1
    exact funext (focus_mul hs.1 hc.1 k)
  ext μ A hA
  have map_full (v : ℝ) : full K k v μ = (K (1-v).toNNReal μ).map (focus v k 0) :=
    Kernel.map_apply _ (focus_meas _ _ _) μ
  rw [Kernel.comp_apply' _ _ _ hA, map_full c,
    lintegral_map ((full K k s).measurable_coe hA) (focus_meas c k 0)]
  simp_rw [a, Measure.map_apply (focus_meas (c*s) k 0) hA]
  rw [← Kernel.comp_apply' (K u.toNNReal) (K (1-c).toNNReal) μ ((focus_meas (c*s) k 0) hA),
    ck, t, map_full (c*s), Measure.map_apply (focus_meas _ _ _) hA]

end Unified.Local17.Physical
