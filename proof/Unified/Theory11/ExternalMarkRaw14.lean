import CellUsual20
import Unified.Theory11.ExternalMarkKernel14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Unified.Stable SHEUnified.G20Desc
open scoped ENNReal NNReal
namespace SHEG14.Marking
variable {Ω V : Type*} [m : MeasurableSpace Ω] [v : MeasurableSpace V]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure V} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 v} {a : Index} {μ : Measure Point}
    {c : W μ → Ω → ℕ} {d : W μ → V → ℕ} {N : Ω → Measure Point}
    {M : V → Measure Point}

def pre {time : Point → ℝ≥0} (ht : Measurable time) (t : ℝ≥0) (A : W μ) : W μ :=
  ⟨A.val ∩ time ⁻¹' Iic t,A.property.1.inter (ht measurableSet_Iic),
    ne_top_of_le_ne_top A.property.2 (measure_mono inter_subset_left)⟩

def post {time : Point → ℝ≥0} (ht : Measurable time) (t : ℝ≥0) (A : W μ) : W μ :=
  ⟨A.val ∩ time ⁻¹' Ioi t,A.property.1.inter (ht measurableSet_Ioi),
    ne_top_of_le_ne_top A.property.2 (measure_mono inter_subset_left)⟩

def take (u : W μ → W μ) (x : Codes μ) : Codes μ := fun A => x (u A)

theorem take_meas (u : W μ → W μ) : Measurable (take u) :=
  Measurable.of_eval fun A => measurable_pi_apply (u A)

theorem split_count {time : Point → ℝ≥0} (ht : Measurable time) (t : ℝ≥0)
    {c : W μ → Ω → ℕ} {N : Ω → Measure Point}
    (h : ∀ A, ∀ᵐ ω ∂P, N ω A.val = (c A ω : ℝ≥0∞)) (i : W μ) :
    ∀ᵐ ω ∂P, code c ω i =
      take (pre ht t) (code c ω) i + take (post ht t) (code c ω) i := by
  filter_upwards [h i,h (pre ht t i),h (post ht t i)] with ω hi hp hq
  have e : i.val = (pre ht t i).val ∪ (post ht t i).val := by
    ext p
    simp [pre,post,← and_or_left,le_or_gt]
  have hd : Disjoint (pre ht t i).val (post ht t i).val :=
    disjoint_left.mpr fun p h1 h2 => not_lt_of_ge (show time p ≤ t from h1.2) h2.2
  rw [e,measure_union hd (post ht t i).property.1,hp,hq] at hi
  unfold take code
  exact_mod_cast hi.symm


@[instance_reducible] def futureCode (c : W μ → Ω → ℕ) (t : ℝ≥0) :=
  ⨆ j : {i : W μ // ∀ p ∈ i.val, t < p.1}, MeasurableSpace.comap (c j.val) inferInstance

theorem old_meas (t : ℝ≥0)
    (hp : ∀ A : W μ, (∀ p ∈ A.val, p.1 ≤ t) → Measurable[F t] (c A)) :
    Measurable[F t] (take (pre measurable_fst t) ∘ code c) := by
  let : MeasurableSpace Ω := F t
  exact Measurable.of_eval fun A => hp (pre measurable_fst t A) fun _ h => h.2

theorem new_meas (t : ℝ≥0) (c : W μ → Ω → ℕ) :
    Measurable[futureCode c t] (take (post measurable_fst t) ∘ code c) := by
  let : MeasurableSpace Ω := futureCode c t
  apply Measurable.of_eval
  intro A
  rw [measurable_iff_comap_le]
  exact le_iSup (fun i : {A : W μ // ∀ p ∈ A.val, t < p.1} =>
    MeasurableSpace.comap (c i.val) inferInstance)
    ⟨post measurable_fst t A,fun _ h => h.2⟩

/-- Couple an arbitrary external PRM with the original reference cloud.
The input is the observation on that cloud. The target is equality of the
entire observed random measure on one full-measure event. -/
theorem couple [StandardBorelSpace V] [Nonempty V] [SigmaFinite μ]
    (D : MarkedPRM a Q G)
    (hc : ∀ A, Measurable (c A)) (hd : ∀ A, Measurable (d A))
    (hn : ∀ A, ∀ᵐ ω ∂P, N ω A.val = (c A ω : ℝ≥0∞))
    (hm : ∀ A, ∀ᵐ ω ∂Q, M ω A.val = (d A ω : ℝ≥0∞))
    (hl : ∀ A, P.map (c A) = Q.map (d A))
    (hi : ∀ (k : ℕ) (A : Fin k → W μ), Pairwise (fun i j => Disjoint (A i).val (A j).val) →
      iIndepFun (fun i => c (A i)) P)
    (hj : ∀ (k : ℕ) (A : Fin k → W μ), Pairwise (fun i j => Disjoint (A i).val (A j).val) →
      iIndepFun (fun i => d (A i)) Q)
    (hp : ∀ t (A : W μ), (∀ x ∈ A.val, x.1 ≤ t) → Measurable[F t] (c A))
    (hq : ∀ t (A : W μ), (∀ x ∈ A.val, x.1 ≤ t) → Measurable[G t] (d A))
    (ind : ∀ t, Indep (F t) (futureCode c t) P) :
    ∃ (R : Measure (Ω × V)) (_hR : IsProbabilityMeasure R)
      (D' : MarkedPRM a R (together F G)),
      (∀ z, D'.N z = D.N z.2) ∧ (∀ A : Set Ω, R (Prod.fst ⁻¹' A) = P A) ∧
      ∀ᵐ z ∂R, N z.1 = M z.2 := by
  have hx : Measurable (code c) := Measurable.of_eval hc
  have hy : Measurable (code d) := Measurable.of_eval hd
  have he := code_law hc hd hn hm hl hi hj
  let κ := condDistrib (id : V → V) (code d) Q
  have hκ : P.map (code c) ⊗ₘ κ = Q.map (fun v => (code d v,v)) := by
    rw [he]
    exact compProd_map_condDistrib hy.aemeasurable measurable_id.aemeasurable
  let R := SHEG14.Marking.join P hx κ
  have hR : IsProbabilityMeasure R := join_prob P hx κ
  have hf (t) : Indep (together F G t) ((futureCounts D.count t).comap Prod.snd) R := by
    have hct : futureCode c t ≤ m := iSup_le fun j => (hc j.val).comap_le
    exact join_indep hx hy hκ (take_meas (pre measurable_fst t))
      (F.le t) hct (G.le t) (future_counts_meas D t) (ind t) (D.future t)
      (old_meas (F:=F) t (hp t)) (new_meas t c) (old_meas (F:=G) t (hq t))
      (split_count measurable_fst t hn)
  let D' := pullPRM (P:=R) (F:=together F G) D measurable_snd (join_snd hx hy hκ)
    (fun t => @measurable_snd Ω V (F t) (G t)) hf
  exact ⟨R,hR,D',fun _ => rfl,outer_fst P (κ.comap _ hx),join_same hx hy hκ hn hm⟩

end SHEG14.Marking
