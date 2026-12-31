import K3CommonStable
import K3Evolution
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local19 Unified.Local19.AbsorptionSign Unified.Stable
open scoped NNReal ENNReal
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index} {γ : ℝ} {μ : FiniteMeasure ℝ} {f : AbsorptionSign.Test}
    {X : Paths.Process Ω} {u : Paths.Field Ω}


open Unified.Gaussian Unified.Theory10 Group13.Band
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F}


variable {ξ : Ω → FiniteMeasure ℝ}
theorem random_integrable (path : Unified.Shift.RandomPaths P F a.val ξ X u) (b d : ℝ≥0) :
    ∀ᵐ w ∂P, Integrable (fun p : ℝ≥0 × ℝ => (u p.1 w p.2 : ℝ)) (base b d) := by
  let T := b+d
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have ht : MeasurePreserving NNReal.toReal (time.restrict (Ioc 0 T))
      (volume.restrict (Ioc (0:ℝ) T)) := by
    refine ⟨he.measurable,?_⟩
    have e : NNReal.toReal ⁻¹' Ioc (0:ℝ) (T:ℝ) = Ioc 0 T := by ext s; simp
    rw [← e, ← Measure.restrict_map he.measurable measurableSet_Ioc,
      time, he.map_comap, NNReal.range_coe, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (0:ℝ) (T:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]
  have hh := ht.prod (MeasurePreserving.id (volume : Measure ℝ))
  filter_upwards [path.field_integrable] with w hw
  have h := hh.integrable_comp_of_integrable ((hw T).mono_measure (show Clock.spaceTime T ≤ volume by
    rw [Conv.spaceTime_eq]; exact Measure.restrict_le_self))
  refine Integrable.mono_measure ?_ (Measure.prod_mono
    (Measure.restrict_mono (show Ioc b (b+d) ⊆ Ioc 0 T from Ioc_subset_Ioc_left bot_le) (le_refl time)) (le_refl volume))
  apply h.congr
  have ae : ∀ᵐ p ∂(time.restrict (Ioc 0 T)).prod (volume : Measure ℝ), p.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ae] with p hp
  simp [Conv.field,indicator_of_mem,mem_Ioc.mp hp,hp.1,hp.2]


theorem evolution_weight (sol : Unified.Shift.JumpEvolution D γ ξ X u)
    (b d : ℝ≥0) (sf : HasCompactSupport (⇑f)) {φ : ℝ → ℝ} (hφ : IsTest φ) :
    ∀ᵐ w ∂P, Integrable (fun q => (f q.2 / (d:ℝ)) • coefficientAt γ u φ w q) (base b d) := by
  have hγ : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr (zero_lt_one.trans a.property.1)) sol.admissible.1
  filter_upwards [random_integrable (a:=a) sol.paths b d] with w hw
  have mu : Measurable (fun p : ℝ≥0 × ℝ => (u p.1 w p.2 : ℝ)) := by
    have h := (SHEClosed.Weighted.field_measurable F sol.paths.predictable).comp
      (show Measurable (fun p : ℝ≥0 × ℝ => (w,((p.1:ℝ),p.2))) by fun_prop)
    simpa [Function.comp_def,Function.uncurry,SHEClosed.Weighted.field] using NNReal.continuous_coe.measurable.comp h
  have hs := source_test b d ⟨hγ,sol.admissible.2⟩ sf mu (fun _ => NNReal.coe_nonneg _) hw
  obtain ⟨C,hC⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have h := hs.bdd_mul (hφ.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun p => hC p.2)
  apply (h.div_const (d:ℝ)).congr
  filter_upwards with p
  simp only [coefficientAt,smul_eq_mul,Function.comp_apply]
  ring

theorem tested_evolution (sol : Unified.Shift.JumpEvolution D γ ξ X u) (b d : ℝ≥0) (hd : 0 < d)
    (sf : HasCompactSupport (⇑f)) (nf : ∀ y, 0 ≤ f y) {φ : ℝ → ℝ} (hφ : IsTest φ) :
    let B := remove a b d hd f.continuous sf nf
    let Q := P[|absent D B]
    letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos D B).ne'
    letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
    ∃ J, (complete_driver D B).Integral (fun z => markField γ u φ z.1 z.2) J ∧
      ∀ᵐ w ∂Q, ∀ t : ℝ≥0, pair (X t w) φ = pair (ξ w) φ +
        (1/2 : ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), drift X φ w s) + J t w -
        ∫ q in {p : ℝ≥0 × ℝ | p.1 ≤ t}, (f q.2 / (d:ℝ)) • coefficientAt γ u φ w q ∂base b d := by
  intro B Q
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos D B).ne'
  letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
  obtain ⟨I,hI,he⟩ := sol.equation φ hφ
  let H := coefficientAt γ u φ
  let g := fun z : Ω × Point => markField γ u φ z.1 z.2
  have mg : Measurable g := hI.predictable.measurable
  have mh (w) : Measurable (H w) := by
    have h := (markField_measurable sol.paths.predictable γ hφ.1.continuous.measurable w).comp
      (show Measurable (fun p : ℝ≥0 × ℝ => (p.1,p.2,(1:ℝ))) by fun_prop)
    unfold H coefficientAt
    simpa [Function.comp_def,markField] using h
  have ev (w) : (fun p => g (w,p)) =ᵐ[(intensity a).restrict B.carrier]
      fun p => p.2.2 • H w (p.1,p.2.1) := by
    filter_upwards [ae_restrict_mem B.measurable] with p hp
    have h : 1 < invHeight a d (f p.2.1) * p.2.2 := hp.2
    have nn : 0 ≤ invHeight a d (f p.2.1) := by
      have := sub_pos.mpr a.property.1
      have := coefficient_pos a
      have := nf p.2.1
      unfold invHeight
      positivity
    have z : 0 ≤ p.2.2 := le_of_not_gt fun hz =>
      (zero_lt_one.trans h).not_ge (mul_nonpos_of_nonneg_of_nonpos nn hz.le)
    simp [g,markField,H,coefficientAt,max_eq_left z,mul_comm]
  have ih := evolution_weight sol b d sf hφ
  have ig : ∀ᵐ w ∂P, IntegrableOn (fun p => g (w,p)) B.carrier (intensity a) := by
    filter_upwards [ih] with w hw
    exact (band_compensator a b d hd f.continuous sf nf _ (mh w) hw).1.integrable.congr (ev w).symm
  refine ⟨_,realize D B mg ig hI.isIntegral,?_⟩
  have hq : Q ≪ P := cond_absolutelyContinuous
  filter_upwards [hq.ae_le ih,hq.ae_le he] with w hw h t
  have eq := debt_time a b d hd f.continuous sf nf _ (mh w) hw t
  have e : debt B (fun p => g (w,p)) t = debt B (fun p => p.2.2 • H w (p.1,p.2.1)) t :=
    integral_congr_ae (ae_restrict_of_ae (ev w))
  rw [(h.2 t).2.2.2,e,eq]
  ring

open Unified.Shift
theorem elapsed_pair (D : MarkedPRM a P F) (r d : ℝ≥0) (hd : 0 < d)
    (sf : HasCompactSupport (⇑f)) (nf : ∀ y, 0 ≤ f y) :
    let τ := fun _ : Ω => r
    let hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)) := isStoppingTime_const F r
    let V := randomPRM D hτ
    let B := remove a 0 d hd f.continuous sf nf
    let Q := P[|absent V B]
    letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos V B).ne'
    letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
    Measurable[F (r+d)] (L V B) ∧
    (∀ E : Set Ω, MeasurableSet[F r] E →
      (∫ w in E, L V B w ∂P) = P.real E ∧
      (∫ w in E, (L V B w)^2 ∂P) = Real.exp ((intensity a).real B.carrier) * P.real E) ∧
    P.withDensity (fun w => ENNReal.ofReal (L V B w)) = Q ∧
    ∀ (ν : Fin 2 → FiniteMeasure ℝ) (Y : Fin 2 → Paths.Process Ω) (v : Fin 2 → Paths.Field Ω),
      (∀ i, LocalSolution D γ (ν i) (Y i) (v i)) →
      ∀ φ : ℝ → ℝ, IsTest φ →
      ∃ J : Fin 2 → ℝ≥0 → Ω → ℝ,
        (∀ i, (complete_driver V B).Integral (fun z => markField γ (density τ (v i)) φ z.1 z.2) (J i)) ∧
        ∀ᵐ w ∂Q, ∀ i, ∀ t : ℝ≥0, pair (Y i (r+t) w) φ = pair (Y i r w) φ +
          (1/2 : ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), drift (path τ (Y i)) φ w s) + J i t w -
          ∫ q in {p : ℝ≥0 × ℝ | p.1 ≤ t}, (f q.2 / (d:ℝ)) •
            coefficientAt γ (density τ (v i)) φ w q ∂base 0 d := by
  intro τ hτ V B Q
  refine ⟨?_,?_,change V B,?_⟩
  · rw [← Unified.Shift.const F r d]
    exact adapted V B (fun p h => by simpa using h.1.2)
  · intro E hm
    apply moments V B (b:=0) (fun p h => h.1.1)
    rwa [Unified.Shift.const,add_zero]
  intro ν Y v sol φ hφ
  choose J hj he using fun i => tested_evolution ((jump_of_solution (sol i)).restart hτ)
    0 d hd sf nf hφ
  exact ⟨J,hj,ae_all_iff.mpr he⟩

#print axioms elapsed_pair
#print axioms tested_evolution
end SHEUnified.K3.Cut