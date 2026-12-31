import Unified.Theory14.SiteCovariance

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {D : Finset ℤ} {L : Model D} {T : ℝ≥0} {Ω : Type}
    {N : ℤ → Ω → Measure Raw} {τ : Ω → WithTop ℝ≥0}
    {X U : ℝ≥0 × Ω → ℤ → ℝ} {ω : Ω}

def untag (p : Mark D) : ℤ × Raw := (p.1.val,p.2)

def legal (L : Model D) (T : ℝ≥0) (N : ℤ → Ω → Measure Raw) (ω : Ω) : Prop :=
  ∀ p ∈ points D N ω, p.2.1 ∈ Ioc 0 T ∧ L.ε ≤ p.2.2.1

theorem SitePRM.legal_ae [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (H : SitePRM P L T N) : ∀ᵐ ω ∂P, legal L T N ω := by
  let A : Set (Mark D) := univ ×ˢ (Ioc 0 T)ᶜ ×ˢ univ
  let B : Set (Mark D) := univ ×ˢ univ ×ˢ Iio L.ε ×ˢ univ
  have ma : MeasurableSet A :=
    MeasurableSet.univ.prod (measurableSet_Ioc.compl.prod MeasurableSet.univ)
  have mb : MeasurableSet B :=
    MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_Iio.prod MeasurableSet.univ))
  have ht : dt T (Ioc 0 T)ᶜ = 0 := by
    rw [dt,Measure.map_apply measurable_real_toNNReal measurableSet_Ioc.compl,
      Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioc.compl)]
    apply measure_mono_null _ (measure_empty (μ := (volume : Measure ℝ)))
    intro r hr
    have h : r.toNNReal ∈ Ioc 0 T := by
      constructor
      · exact Real.toNNReal_pos.mpr hr.2.1
      · rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hr.2.1.le]
        exact hr.2.2
    exact (hr.1 h).elim
  have ha : intensity L T A = 0 := by
    unfold A
    rw [intensity,Measure.prod_prod,Measure.prod_prod,ht]
    simp
  have hk : K L (Iio L.ε) = 0 := by
    rw [K,Measure.restrict_apply measurableSet_Iio,inter_comm,Ici_inter_Iio,
      Ico_eq_empty_of_le le_rfl,measure_empty]
  have hb : intensity L T B = 0 := by
    unfold B
    rw [intensity,Measure.prod_prod,Measure.prod_prod,tail,Measure.prod_prod,hk]
    simp
  filter_upwards [H.input.avoid ma ha,H.input.avoid mb hb] with w h₁ h₂ p hp
  exact ⟨of_not_not fun h => h₁ hp ⟨mem_univ _,h,mem_univ _⟩,
    le_of_not_gt fun h => h₂ hp ⟨mem_univ _,mem_univ _,h,mem_univ _⟩⟩

/-- Before a safe level, the original stopped threshold has exactly the
same value as the tagged one, including equality at the upper endpoint. -/
theorem arrival_iff (safe : (T : WithTop ℝ≥0) < τ ω) (ok : legal L T N ω)
    (pos : ∀ r ∈ Ioc 0 T, ∀ i ∈ D, 0 ≤ U (r,ω) i) (p : Mark D) :
    untag p ∈ arrivals L N τ U ω ↔
    p ∈ taken L T (points D N ω) (sample D U ω) := by
  by_cases hp : p ∈ points D N ω
  · obtain ⟨ht,hz⟩ := ok p hp
    have hs : (p.2.1 : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.mpr ht.2).trans safe.le
    have h1 : 1 ≤ N p.1.val ω {p.2} := hp
    simp only [untag,arrivals,taken,time,sample,mem_ofPred_eq,Real.toNNReal_coe,
      pack_site (pos p.2.1 ht),ite_eq_left (And.intro ht.1 hs),p.1.property,h1,hp,hz,
      NNReal.coe_pos.mpr ht.1,NNReal.coe_le_coe.mpr ht.2,true_and]
  · exact ⟨fun h => (hp h.2.1).elim,fun h => (hp h.1).elim⟩

theorem arrivals_image (safe : (T : WithTop ℝ≥0) < τ ω) (ok : legal L T N ω)
    (pos : ∀ r ∈ Ioc 0 T, ∀ i ∈ D, 0 ≤ U (r,ω) i) :
    untag '' taken L T (points D N ω) (sample D U ω) = arrivals L N τ U ω := by
  ext a
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (arrival_iff safe ok pos p).mpr hp
  · intro h
    let p : Mark D := (⟨a.1,h.1⟩,a.2)
    exact ⟨p,(arrival_iff safe ok pos p).mp h,rfl⟩

/-- Reusable positive left limit on the unhit part of the layer. -/
theorem pre_positive (safe : (T : WithTop ℝ≥0) < τ ω)
    (pos : ∀ r : ℝ≥0, (r : WithTop ℝ≥0) < τ ω → ∀ i ∈ D, 0 ≤ X (r,ω) i)
    (left : ∀ r : ℝ≥0, 0 < r → (r : WithTop ℝ≥0) ≤ τ ω → ∀ i ∈ D,
      Tendsto (fun t => X (t,ω) i) (𝓝[<] r) (𝓝 (U (r,ω) i))) :
    ∀ r ∈ Ioc 0 T, ∀ i ∈ D, 0 ≤ U (r,ω) i := by
  intro r hr i hi
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hr.1⟩
  have ht := (WithTop.coe_le_coe.mpr hr.2).trans safe.le
  apply ge_of_tendsto (left r hr.1 ht i hi)
  filter_upwards [self_mem_nhdsWithin] with u hr'
  exact pos u ((WithTop.coe_lt_coe.mpr hr').trans_le ht) i hi

end Unified.Theory14.Dual
