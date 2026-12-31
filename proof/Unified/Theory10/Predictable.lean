import Unified.Theory10.Isometry

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) (B : Window a)
    {f : Ω × Point → ℝ}

def RetainedOn (B : Window a) (f : Ω × Point → ℝ) : Prop :=
  ∀ z, z.2 ∈ B.carrier → f z = 0

theorem supported_mem (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (hf : MemLp f 2 (P.prod (intensity a))) :
    hf.toLp f ∈ hull (cells B P F) := by
  let S : Set (Ω × Point) := Prod.snd ⁻¹' B.carrierᶜ
  have hm : MeasurableSet S := measurable_snd B.measurable.compl
  let V := hull (cells B P F)
  let M := restrictL2 (μ := P.prod (intensity a)) hm
  have gen (b : Block a F) : M (b.fieldClass P) = (keep B b).fieldClass P := by
    apply Lp.ext
    refine (restrictL2_ae hm _).trans ?_
    have hb (d : Block a F) : ⇑(d.fieldClass P) =ᵐ[P.prod (intensity a)]
        (d.event ×ˢ d.cell.carrier).indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    refine (hb b).indicator.trans (EventuallyEq.trans ?_ (hb (keep B b)).symm)
    apply Eventually.of_forall
    intro z
    rw [indicator_indicator,show S ∩ (b.event ×ˢ b.cell.carrier) =
      ((keep B b).event ×ˢ (keep B b).cell.carrier) by
        ext p
        exact ⟨fun hp => ⟨hp.2.1,hp.2.2,hp.1⟩,fun hp => ⟨hp.2.2,hp.1,hp.2.1⟩⟩]
  have he : M (hf.toLp f) = hf.toLp f := by
    apply Lp.ext
    filter_upwards [restrictL2_ae hm (hf.toLp f),hf.coeFn_toLp] with z hz he
    change restrictL2 hm (hf.toLp f) z = _
    rw [hz]
    by_cases hmem : z ∈ S
    · exact indicator_of_mem hmem _
    rw [indicator_of_notMem hmem,he,hs z (by simpa [S] using hmem)]
  rw [← he]
  have hc : IsClosed (M ⁻¹' (V : Set (Lp ℝ 2 (P.prod (intensity a))))) :=
    (Submodule.isClosed_topologicalClosure _).preimage (continuous_restrictL2 hm)
  have helem : hf.toLp f ∈ closure (↑(elementary a P F) : Set (Lp ℝ 2 (P.prod (intensity a)))) :=
    h.mem_closure hf
  refine closure_minimal ?_ hc helem
  intro x hx
  change M x ∈ V
  refine Submodule.span_induction (p := fun z _ => M z ∈ V) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨b,rfl⟩
    rw [gen]
    exact (seed (cells B P F) b).property
  · have hz : M 0 = 0 := by
      apply Lp.ext
      filter_upwards [restrictL2_ae hm (0 : Lp ℝ 2 (P.prod (intensity a))),
        Lp.coeFn_zero ℝ 2 (P.prod (intensity a))] with p h0 h1
      change restrictL2 hm (0 : Lp ℝ 2 (P.prod (intensity a))) p = _
      rw [h0,h1]
      by_cases hp : p ∈ S
      · rw [indicator_of_mem hp,h1]
      rw [indicator_of_notMem hp]
      rfl
    rw [hz]
    exact V.zero_mem
  · intro x y _ _ hx hy
    have eq : M (x+y) = M x + M y := by
      apply Lp.ext
      filter_upwards [restrictL2_ae hm (x+y),Lp.coeFn_add x y,Lp.coeFn_add (M x) (M y),
        restrictL2_ae hm x,restrictL2_ae hm y] with z h1 h2 h3 h4 h5
      unfold M at *
      rw [h1,h3,Pi.add_apply,h4,h5]
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz,indicator_of_mem hz,indicator_of_mem hz,h2]
        rfl
      simp [hz]
    rw [eq]
    exact V.add_mem hx hy
  · intro c x _ hx
    have eq : M (c • x) = c • M x := by
      apply Lp.ext
      filter_upwards [restrictL2_ae hm (c • x),Lp.coeFn_smul c x,
        Lp.coeFn_smul c (M x),restrictL2_ae hm x] with z h1 h2 h3 h4
      unfold M at *
      rw [h1,h3,Pi.smul_apply,h4]
      by_cases hz : z ∈ S <;> simp [hz,h2]
    rw [eq]
    exact V.smul_mem _ hx

theorem square_switch (hf : MemLp f 2 (P.prod (intensity a))) :
    MemLp f 2 ((capMeasure D B).prod (intensity a)) :=
  hf.of_measure_le_smul (ENNReal.inv_ne_top.mpr (absent_pos D B).ne') (cap_prod_le D B)

def retainedIntegral (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (hf : MemLp f 2 ((capMeasure D B).prod (intensity a))) : Lp ℝ 2 (capMeasure D B) :=
  capIntegral D B ⟨hf.toLp f,supported_mem B h hs hf⟩

theorem retained_isometry (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (hf : MemLp f 2 ((capMeasure D B).prod (intensity a))) :
    (∫ ω, retainedIntegral D B h hs hf ω ^ 2 ∂capMeasure D B) =
      ∫ z, f z ^ 2 ∂(capMeasure D B).prod (intensity a) := by
  have he : ‖retainedIntegral D B h hs hf‖ = ‖hf.toLp f‖ :=
    (capIntegral D B).norm_map _
  have hi := congrArg (fun x : ℝ => x^2) he
  simp only [← real_inner_self_eq_norm_sq,L2.inner_def] at hi
  refine (integral_congr_ae ?_).trans (hi.trans (integral_congr_ae ?_))
  · filter_upwards with ω
    simp [sq]
  filter_upwards [hf.coeFn_toLp] with z hz
  simp [hz,sq]

theorem predictable_switch (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (hf : MemLp f 2 (P.prod (intensity a))) :
    ⇑(retainedIntegral D B h hs (square_switch D B hf)) =ᵐ[capMeasure D B]
      D.predictableIntegral h hf := by
  let x : hull (cells B P F) := ⟨_,supported_mem B h hs hf⟩
  have e : changeInput D B x = ⟨_,supported_mem B h hs (square_switch D B hf)⟩ := by
    apply Subtype.ext
    apply Lp.ext
    exact (input_ae D B (hf.toLp f)).trans
      (((Measure.absolutelyContinuous_of_le_smul (cap_prod_le D B)).ae_eq hf.coeFn_toLp).trans
        (square_switch D B hf).coeFn_toLp.symm)
  unfold retainedIntegral
  rw [← e,interchange]
  exact output_ae D B _

end Unified.Theory10
#print axioms Unified.Theory10.retained_isometry
#print axioms Unified.Theory10.predictable_switch
