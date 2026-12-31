import CMStableSymmetry
import CMBranchGeometry

/-! Stable array terminal diagnostics, with the same costs as the
Gaussian branch. Only positive ordered pairs contribute to the mass.
The cutoff on failure excludes infinite fourth moments. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {α : Index}
open Unified Unified.Local16 G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (N : MarkedPRM α P F) [F.IsComplete P] [F.IsRightContinuous] {h : ℝ≥0}
open SHEClosed.Actual.Tight
open DotCM.Mix (raw4 raw4_meas raw4_ok profile profile_closed fourth cond_sum)

def ticket (S : Set MarkedData) : Ω → ℝ :=
  (fullArray N .all ⁻¹' S).indicator (fun _ => (1:ℝ))

omit [F.IsRightContinuous] in
theorem ticket_int {S : Set MarkedData} (hs : MeasurableSet S) : Integrable (ticket N S) P :=
  (integrable_const _).indicator (fullArray_meas_filtered N .all hs)

def good (M J : MarkedData → ℝ) (H : Set MarkedData) (δ A B : ℝ) : Set MarkedData :=
  {a | δ ≤ M a ∧ M a ≤ A ∧ J a ≤ B ∧ a ∉ H}

theorem good_meas {m : MeasurableSpace MarkedData}
    {M J : MarkedData → ℝ} {H : Set MarkedData}
    (hm : Measurable[m] M) (hj : Measurable[m] J) (hh : MeasurableSet[m] H)
    (δ A B : ℝ) : MeasurableSet[m] (good M J H δ A B) :=
  (measurableSet_le measurable_const hm).inter ((measurableSet_le hm measurable_const).inter
    ((measurableSet_le hj measurable_const).inter hh.compl))


theorem success_majorant {M J : MarkedData → ℝ} {H : Set MarkedData}
    {δ A B q : ℝ} (hd : 0 < δ) (ha : 0 < A) (hb : 0 < B) (hq : 1 < q)
    (a : MarkedData) (hm : 0 ≤ M a) (hj : 0 ≤ J a) :
    M a ≤ δ + (A^(q-1))⁻¹ * (M a)^q + A/B*J a +
      A * H.indicator (fun _ => (1:ℝ)) a +
      A * (good M J H δ A B).indicator (fun _ => (1:ℝ)) a := by
  classical
  have h1 : 0 ≤ (A^(q-1))⁻¹ * (M a)^q := by positivity
  have h2 : 0 ≤ A/B*J a := by positivity
  have h3 : 0 ≤ A * H.indicator (fun _ => (1:ℝ)) a :=
    mul_nonneg ha.le (indicator_nonneg (fun _ _ => zero_le_one) _)
  have h4 : 0 ≤ A * (good M J H δ A B).indicator (fun _ => (1:ℝ)) a :=
    mul_nonneg ha.le (indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases d : δ ≤ M a
  · by_cases h : M a ≤ A
    · by_cases j : J a ≤ B
      · by_cases k : a ∈ H
        · rw [indicator_of_mem k]
          linarith
        · rw [indicator_of_mem (show a ∈ good M J H δ A B from ⟨d,h,j,k⟩)]
          linarith
      · have he : A ≤ A/B*J a := by
          rw [div_mul_eq_mul_div,le_div_iff₀ hb]
          exact mul_le_mul_of_nonneg_left (not_le.mp j).le ha.le
        linarith
    · have he : M a ≤ (A^(q-1))⁻¹ * (M a)^q := by
        rw [le_inv_mul_iff₀ (Real.rpow_pos_of_pos ha _)]
        have hm' := hd.trans_le d
        calc
          _ ≤ (M a)^(q-1) * M a :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le (not_le.mp h).le
              (sub_nonneg.mpr hq.le)) hm
          _ = (M a)^q := by rw [Real.rpow_sub hm',Real.rpow_one,div_mul_cancel₀ _ hm'.ne']
      linarith
  · linarith


set_option maxHeartbeats 1800000 in
omit [F.IsRightContinuous] in
theorem success_probability {s : ℝ≥0} {M J w : MarkedData → ℝ} {H : Set MarkedData}
    {δ A B q c K ε p : ℝ} (hd : 0 < δ) (ha : 0 < A) (hb : 0 < B) (hq : 1 < q)
    (hbudget : δ + (A^(q-1))⁻¹*K + A/B*K + A*ε + A*p ≤ c)
    (mM : Measurable M) (mJ : Measurable J) (mH : MeasurableSet H)
    (h0 : ∀ᵐ a ∂P.map (fullArray N .all), 0 ≤ M a ∧ 0 ≤ J a)
    (hM : Integrable (M ∘ fullArray N .all) P)
    (hQ : Integrable (fun ω => (M (fullArray N .all ω))^q) P)
    (hJ : Integrable (J ∘ fullArray N .all) P)
    (h : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
      c ≤ P[M ∘ fullArray N .all | F s] ω ∧
      P[fun z => (M (fullArray N .all z))^q | F s] ω ≤ K ∧
      P[J ∘ fullArray N .all | F s] ω ≤ K ∧ P[ticket N H | F s] ω ≤ ε) :
    ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
      p ≤ P[ticket N (good M J H δ A B) | F s] ω := by
  let a := (A^(q-1))⁻¹
  let b := A/B
  let S := good M J H δ A B
  let Q := fun z => (M (fullArray N .all z))^q
  let d := fun _ : Ω => δ
  let u := d + a • Q
  let v := u + b • (J ∘ fullArray N .all)
  let y := v + A • ticket N H
  have hH := ticket_int N mH
  have hS := ticket_int N (good_meas mM mJ mH δ A B)
  have id' : Integrable d P := integrable_const _
  have iu : Integrable u P := id'.add (hQ.const_mul a)
  have iv : Integrable v P := iu.add (hJ.const_mul b)
  have iy : Integrable y P := iv.add (hH.const_mul A)
  have he : M ∘ fullArray N .all ≤ᵐ[P] y + A • ticket N S := by
    filter_upwards [ae_of_ae_map (fullArray_meas_filtered N .all).aemeasurable h0] with ω hω
    exact success_majorant (H:=H) hd ha hb hq (fullArray N .all ω) hω.1 hω.2
  have hl := condExp_mono (m:=F s) hM (iy.add (show Integrable (A • ticket N S) P from hS.const_mul A)) he
  filter_upwards [h,hl,cond_sum (F:=F) s id' hQ a,cond_sum (F:=F) s iu hJ b,
    cond_sum (F:=F) s iv hH A,cond_sum (F:=F) s iy hS A] with ω hω hm e1 e2 e3 e4 hw
  obtain ⟨hc,hq',hj,hh⟩ := hω hw
  have ed : P[d | F s] ω = δ := congrFun (condExp_const (μ:=P) (F.le s) δ) ω
  rw [e4,e3,e2,e1,ed] at hm
  have h1 := mul_le_mul_of_nonneg_left hq' (show 0 ≤ a by unfold a; positivity)
  have h2 := mul_le_mul_of_nonneg_left hj (show 0 ≤ b by unfold b; positivity)
  have h3 := mul_le_mul_of_nonneg_left hh ha.le
  apply le_of_mul_le_mul_left _ ha
  change δ + a*K + b*K + A*ε + A*p ≤ c at hbudget
  linarith only [hc,hm,h1,h2,h3,hbudget]


open Classical in
def delta (w : MarkedData → ℝ) (X Y : MarkedData → Strong.State) (a : MarkedData) : Measure ℝ :=
  if 0 < w a ∧ (X a).toMeasure ≤ (Y a).toMeasure then (Y a).toMeasure - (X a).toMeasure else 0


def normMass (h a : ℝ) (D : MarkedData → Measure ℝ) (z : MarkedData) :=
  (D z).real univ / h^a

def normFourth (h a x : ℝ) (D : MarkedData → Measure ℝ) (z : MarkedData) :=
  (raw4 x (D z)).toReal / (h^a * h^2)

def failed (h x k C : ℝ) (X : MarkedData → Strong.State) (D : MarkedData → Measure ℝ) :=
  {z | raw4 x (D z) = ∞} ∪ (X ⁻¹' profile h x k C)ᶜ

section
variable {u : MeasurableSpace MarkedData} {w : MarkedData → ℝ}
    {X Y : MarkedData → Strong.State} {D : MarkedData → Measure ℝ}

theorem delta_meas (mw : Measurable[u] w) (mx : Measurable[u] X) (my : Measurable[u] Y) :
    Measurable[u] (delta w X Y) := by
  classical
  have mo : MeasurableSet[u] {z | 0 < w z ∧ (X z).toMeasure ≤ (Y z).toMeasure} :=
    by
      have h1 : MeasurableSet[u] {z | (0:ℝ) < w z} := measurableSet_lt measurable_const mw
      have h2 : MeasurableSet[u] {z | (X z).toMeasure ≤ (Y z).toMeasure} :=
        (mx.prodMk my) Series.measure_order_closed.measurableSet
      exact h1.inter h2
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hx := (Measure.measurable_coe hS).comp (measurable_subtypeVal.comp mx)
  have hy := (Measure.measurable_coe hS).comp (measurable_subtypeVal.comp my)
  have he : (fun z => delta w X Y z S) =
      (fun z => if 0 < w z ∧ (X z).toMeasure ≤ (Y z).toMeasure then
        (Y z).toMeasure S - (X z).toMeasure S else 0) := by
    funext z
    by_cases h : 0 < w z ∧ (X z).toMeasure ≤ (Y z).toMeasure
    · simp only [delta,ite_eq_left h,Measure.sub_apply hS h.2]
    · simp [delta,h]
  rw [he]
  exact Measurable.ite mo (hy.sub hx) measurable_const

theorem diagnostics {h : ℝ} (hh : 0 < h) (a x k C : ℝ) (mx : Measurable[u] X)
    (md : Measurable[u] D) :
    Measurable[u] (normMass h a D) ∧ Measurable[u] (normFourth h a x D) ∧
      MeasurableSet[u] (failed h x k C X D) :=
  ⟨((Measure.measurable_coe MeasurableSet.univ).comp md).ennreal_toReal.div_const _,
    ((raw4_meas x).comp md).ennreal_toReal.div_const _,
    (((raw4_meas x).comp md) (measurableSet_singleton ∞)).union
      (mx (profile_closed hh x k C).measurableSet).compl⟩

theorem selected {h δ B : ℝ} (hh : 0 < h) (hd : 0 < δ) (hb : 0 ≤ B)
    (A a x k C : ℝ) (w : MarkedData → ℝ) (X Y : MarkedData → Strong.State) (z : MarkedData)
    (hz : z ∈ good (normMass h a (delta w X Y)) (normFourth h a x (delta w X Y))
      (failed h x k C X (delta w X Y)) δ A B) :
    let η := (Y z).toMeasure - (X z).toMeasure
    0 < w z ∧ (X z).toMeasure ≤ (Y z).toMeasure ∧
      η + (X z).toMeasure = (Y z).toMeasure ∧
      0 < η.real univ ∧ h^a*δ ≤ η.real univ ∧ η.real univ ≤ h^a*A ∧
      Integrable (fun y => |y-x|^4) η ∧
      (η.real univ)⁻¹ * fourth x η ≤ (B/δ)*h^2 ∧ X z ∈ profile h x k C := by
  classical
  obtain ⟨hl,hu,hj,hf⟩ := hz
  have h0 := Real.rpow_pos_of_pos hh a
  have ho : 0 < w z ∧ (X z).toMeasure ≤ (Y z).toMeasure := by
    by_contra hh'
    have he : normMass h a (delta w X Y) z = 0 := by simp [normMass,delta,hh']
    exact hd.not_ge (hl.trans_eq he)
  let η := (Y z).toMeasure - (X z).toMeasure
  have he : delta w X Y z = η := by simp [delta,η,ho]
  have hi : raw4 x η ≠ ∞ := by
    intro e
    exact hf (Or.inl (show raw4 x (delta w X Y z) = ∞ by rw [he]; exact e))
  have hpr : X z ∈ profile h x k C := by
    by_contra h
    exact hf (Or.inr h)
  simp only [normMass,normFourth,he] at hl hu hj
  have h₁ := (le_div_iff₀ h0).mp hl
  have h₂ := (div_le_iff₀ h0).mp hu
  have h₃ := (div_le_iff₀ (by positivity : 0 < h^a*h^2)).mp hj
  have hp := (mul_pos hd h0).trans_le h₁
  obtain ⟨hf',he'⟩ := raw4_ok hi
  refine ⟨ho.1,ho.2,Measure.sub_add_cancel_of_le ho.2,hp,by rwa [mul_comm],
    by rw [mul_comm]; exact h₂,hf',?_,hpr⟩
  change (η.real univ)⁻¹ * fourth x η ≤ _
  rw [he',inv_mul_le_iff₀ hp]
  refine h₃.trans ?_
  calc
    _ = δ*h^a*(B/δ*h^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)
end


end DotCM.Gate
#check @DotCM.Gate.ticket_int
#print axioms DotCM.Gate.ticket_int
#check @DotCM.Gate.good_meas
#print axioms DotCM.Gate.good_meas
#check @DotCM.Gate.success_majorant
#print axioms DotCM.Gate.success_majorant
#check @DotCM.Gate.success_probability
#print axioms DotCM.Gate.success_probability
#check @DotCM.Gate.delta_meas
#print axioms DotCM.Gate.delta_meas
#check @DotCM.Gate.diagnostics
#print axioms DotCM.Gate.diagnostics
#check @DotCM.Gate.selected
#print axioms DotCM.Gate.selected
