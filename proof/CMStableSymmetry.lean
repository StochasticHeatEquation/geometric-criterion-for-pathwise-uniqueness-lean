import CMStablePast

/-! Causality of both directions of the actual marked array
involution and invariance of every completed starting weight. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} {c : ℝ}
open Unified Unified.Local16 G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) [F.IsComplete P] [F.IsRightContinuous] {h : ℝ≥0}

open DotCM.Cells
variable {s : ℝ≥0} {x : ℝ}
    {g : Measure Point → MarkedData} {T : MarkedData → MarkedData}

theorem edit_known (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (mg : Measurable g) (hg : fullArray D .all =ᵐ[P] g ∘ D.N)
    (mt : Measurable T)
    (ht : ∀ᵐ ν ∂P.map D.N, T (g ν) = g (physicalEdit a s hh x hc ν)) (t : ℝ≥0) :
    @Measurable _ _ (markPast D t) (markPast D t) T := by
  intro S hS
  let w := S.indicator (fun _ => (1:ℝ))
  have hw : Measurable[markPast D t] w := measurable_const.indicator hS
  obtain ⟨f,mf,he⟩ := past_read D mg hg hw
  have mn : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  have hu := physical_law D s hh x hc
  have hm := mf.comp (hu.measurable.comp (counts_seen D t))
  have ha : Measurable[Couple.jumpPast D t] (fun ω => w (T (fullArray D .all ω))) := by
    apply Strong.meas_mod_null (P:=P) (fun _ => Couple.jumpPast_null D t) hm
    filter_upwards [hg,ae_of_ae_map mn.aemeasurable ht,
      ae_of_ae_map mn.aemeasurable (hu.quasiMeasurePreserving.ae he),
      Unified.Theory11.Insertion.window_finite D (actualBand a s hh x hc)] with ω h1 h2 h3 h4
    change f (physicalEdit a s hh x hc ((D.N ω).restrict (seen t))) = _
    rw [physical_causal s hh x hc h4,h1,Function.comp_apply,h2]
    exact h3.symm
  refine ⟨mt hS.1,?_⟩
  change MeasurableSet[Couple.jumpPast D t] (fullArray D .all ⁻¹' (T ⁻¹' S))
  have e : fullArray D .all ⁻¹' (T ⁻¹' S) =
      (fun ω => w (T (fullArray D .all ω))) ⁻¹' {1} := by
    ext ω
    by_cases h : T (fullArray D .all ω) ∈ S <;> simp [w,indicator,h]
  rw [e]
  exact ha (measurableSet_singleton _)

theorem weight_unchanged (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (mg : Measurable g) (hg : fullArray D .all =ᵐ[P] g ∘ D.N)
    (mt : Measurable T)
    (ht : ∀ᵐ ν ∂P.map D.N, T (g ν) = g (physicalEdit a s hh x hc ν))
    {w : MarkedData → ℝ} (hw : Measurable[markPast D s] w) :
    ∀ᵐ z ∂P.map (fullArray D .all), w (T z) = w z := by
  obtain ⟨f,mf,he⟩ := past_read D mg hg hw
  have hu := physical_law D s hh x hc
  have mw := hw.mono (markPast_le D s) le_rfl
  rw [← (joint_law D mg hg).map_eq]
  apply (ae_map_iff mg.aemeasurable (measurableSet_eq_fun (mw.comp mt) mw)).mpr
  filter_upwards [ht,he,hu.quasiMeasurePreserving.ae he] with ν h1 h2 h3
  have e : oldMarks s (physicalEdit a s hh x hc ν) = oldMarks s ν := by
    ext S hs
    rw [oldMarks,oldMarks,Measure.restrict_apply hs,Measure.restrict_apply hs]
    exact physical_away s hh x hc ν (hs.inter (seen_meas s)) (fun _ hp => Or.inl hp.2)
  rw [Function.comp_apply,h1,h2,h3,e]

theorem branch_law {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    (hi : Function.Involutive T) (ht : MeasurePreserving T ρ ρ)
    {S : Set MarkedData} (ms : MeasurableSet S) :
    let V := T ⁻¹' S
    let L := V.indicator (fun _ => (1:ℝ))
    Set.InjOn T S ∧ V = T '' S ∧ Measurable L ∧ (∀ z, 0 ≤ L z) ∧
    (∀ z ∉ V, L z = 0) ∧ (∀ z ∈ V, L z = 1) ∧
    ∀ d : MarkedData → ℝ, Measurable d → (∃ b, ∀ z, ‖d z‖ ≤ b) →
      Integrable (S.indicator (d ∘ T)) ρ ∧ Integrable (fun z => L z * d z) ρ ∧
      (∫ z, S.indicator (d ∘ T) z ∂ρ) = ∫ z, L z * d z ∂ρ := by
  intro V L
  have mv : MeasurableSet V := ht.measurable ms
  refine ⟨hi.injective.injOn,?_,measurable_const.indicator mv,
    indicator_nonneg (fun _ _ => zero_le_one),fun _ h => indicator_of_notMem h _,
    fun _ h => indicator_of_mem h _,?_⟩
  · ext z
    exact ⟨fun h => ⟨T z,h,hi z⟩,by rintro ⟨v,hv,rfl⟩;change T (T v) ∈ S; rwa [hi v]⟩
  intro d md hb
  obtain ⟨b,hb⟩ := hb
  have e : (fun z => L z * d z) = V.indicator d := by
    funext z
    by_cases h : z ∈ V <;> simp [L,h]
  have e' : S.indicator (d ∘ T) = V.indicator d ∘ T := by
    funext z
    by_cases h : z ∈ S <;> simp [V,indicator,hi z,h]
  rw [e,e']
  have hm := md.indicator mv
  have hd : Integrable (V.indicator d) ρ :=
    (Integrable.of_bound md.aestronglyMeasurable b (ae_of_all _ hb)).indicator mv
  have hd' : Integrable (S.indicator (d ∘ T)) ρ :=
    (Integrable.of_bound (md.comp ht.measurable).aestronglyMeasurable b
      (ae_of_all _ fun z => hb (T z))).indicator ms
  rw [e'] at hd'
  refine ⟨hd',hd,?_⟩
  simp only [Function.comp_apply]
  rw [← integral_map (μ:=ρ) ht.measurable.aemeasurable hm.aestronglyMeasurable,ht.map_eq]

end DotCM.Gate
#check @DotCM.Gate.edit_known
#print axioms DotCM.Gate.edit_known
#check @DotCM.Gate.weight_unchanged
#print axioms DotCM.Gate.weight_unchanged
#check @DotCM.Gate.branch_law
#print axioms DotCM.Gate.branch_law
