import SiteBrownian

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable {E : Type*} [MeasurableSpace E] {R : Ω → E} {U V : Ω → ℝ}

def Recorded (P : Measure Ω) (R : Ω → E) (U : Ω → ℝ) :=
  ∃ f : E → ℝ, Measurable f ∧ ∀ᵐ ω ∂P, U ω = f (R ω)

omit [IsProbabilityMeasure P] in
theorem Recorded.augmented (h : Recorded P R U) {G : MeasurableSpace Ω} (hr : Measurable[G] R) : Measurable[aug P G] U := by
  let : MeasurableSpace Ω := m
  obtain ⟨f,mf,hf⟩ := h
  have hg : Measurable[G] (f ∘ R) := by
    let : MeasurableSpace Ω := G
    exact mf.comp hr
  exact aug_meas (P := P) hg hf

omit [IsProbabilityMeasure P] in
theorem Recorded.eq (h : Recorded P R U) (e : V =ᵐ[P] U) : Recorded P R V := by
  obtain ⟨f,mf,hf⟩ := h
  exact ⟨f,mf,e.trans (show U =ᵐ[P] f ∘ R from hf)⟩

omit [IsProbabilityMeasure P] in
theorem Recorded.post (h : Recorded P R U) {g : ℝ → ℝ} (mg : Measurable g) :
    Recorded P R (fun ω => g (U ω)) := by
  obtain ⟨f,mf,hf⟩ := h
  exact ⟨g ∘ f,mg.comp mf,hf.mono fun _ e => congrArg g e⟩

omit [IsProbabilityMeasure P] in
theorem Recorded.mul (h : Recorded P R U) (k : Recorded P R V) :
    Recorded P R (fun ω => U ω * V ω) := by
  obtain ⟨f,mf,hf⟩ := h
  obtain ⟨g,mg,hg⟩ := k
  refine ⟨fun r => f r * g r,mf.mul mg,?_⟩
  filter_upwards [hf,hg] with ω a b
  simp only [a,b]

omit [IsProbabilityMeasure P] in
theorem Recorded.add (h : Recorded P R U) (k : Recorded P R V) :
    Recorded P R (fun ω => U ω + V ω) := by
  obtain ⟨f,mf,hf⟩ := h
  obtain ⟨g,mg,hg⟩ := k
  refine ⟨fun r => f r + g r,mf.add mg,?_⟩
  filter_upwards [hf,hg] with ω a b
  simp only [a,b]

omit [IsProbabilityMeasure P] in
theorem recorded_sum {ι : Type*} (s : Finset ι) {u : ι → Ω → ℝ}
    (h : ∀ j ∈ s, Recorded P R (u j)) : Recorded P R (fun ω => ∑ j ∈ s, u j ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,measurable_const,ae_of_all _ fun _ => by simp⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

omit [IsProbabilityMeasure P] in
theorem recorded_limit {u : ℕ → Ω → ℝ} (h : ∀ j, Recorded P R (u j))
    (hl : TendstoInMeasure P u atTop U) : Recorded P R U := by
  choose f mf hf using h
  obtain ⟨q,_,hq⟩ := hl.exists_seq_tendsto_ae
  refine ⟨fun r => limsup (fun k => f (q k) r) atTop,
    Measurable.limsup (fun k => mf (q k)),?_⟩
  filter_upwards [ae_all_iff.mpr hf,hq] with ω he he'
  exact (he'.congr (fun k => he (q k))).limsup_eq.symm

abbrev WhiteRecord (n : ℕ) (t : ℝ≥0) := sites n → Iic t → ℝ

def cellRecord (W : WhiteNoise P F) (M : Model (sites n)) (t : ℝ≥0) (ω : Ω) :
    WhiteRecord n t := fun i s => W.value ((spatial M i).rectangle 0 s) ω

theorem cellRecord_raw (W : WhiteNoise P F) (M : Model (sites n)) (t : ℝ≥0) :
    Measurable[W.rawFiltration t] (cellRecord W M t) := by
  let : MeasurableSpace Ω := W.rawFiltration t
  refine Measurable.of_eval (fun i => Measurable.of_eval (fun s => ?_))
  exact Measurable.of_comap_le (le_iSup (fun B : {B : NoiseSet // ∀ p ∈ B.carrier, p.1 ≤ (t:ℝ)} =>
    MeasurableSpace.comap (W.value B.val) inferInstance)
    ⟨(spatial M i).rectangle 0 s, fun _ h => h.1.2.trans s.property⟩)

theorem cellRecord_step (W : WhiteNoise P F) (M : Model (sites n)) (i : sites n)
    {a b t : ℝ≥0} (hab : a ≤ b) (hb : b ≤ t) :
    Recorded P (cellRecord W M t) (W.value ((spatial M i).rectangle a b)) := by
  refine ⟨fun r => r i ⟨b,hb⟩ - r i ⟨a,hab.trans hb⟩,by fun_prop,?_⟩
  filter_upwards [W.rectangle_split_ae (spatial M i) (s := 0) bot_le hab] with ω h
  simp only [cellRecord,h,add_sub_cancel_left]

theorem mesh_record (W : WhiteNoise P F) (M : Model (sites n)) (i : sites n)
    {t b : ℝ≥0} (hb : b ≤ t) {H : ℝ≥0 → Ω → ℝ}
    (hr : ∀ s ≤ b, Recorded P (cellRecord W M t) (H s)) (k : ℕ) :
    Recorded P (cellRecord W M t) (meshPay W (spatial M i) H k b) := by
  have h (u v : ℝ≥0) (a : u ≤ v) (d : v ≤ b) :
      Recorded P (cellRecord W M t) (stepPay W (spatial M i) H u v) :=
    (hr _ (a.trans d)).mul (cellRecord_step W M i a (d.trans hb))
  have hm := (mesh_bracket k b).1
  refine Recorded.add (recorded_sum _ ?_) (h _ _ hm le_rfl)
  intro j hj
  exact h _ _ (mesh_mono k (Nat.le_succ j))
    ((mesh_mono k (Finset.mem_range.mp hj)).trans hm)

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.recorded_limit
#print axioms Unified.Theory12.DC30.recorded_limit
#check Unified.Theory12.DC30.cellRecord_raw
#print axioms Unified.Theory12.DC30.cellRecord_raw
#check Unified.Theory12.DC30.mesh_record
#print axioms Unified.Theory12.DC30.mesh_record
