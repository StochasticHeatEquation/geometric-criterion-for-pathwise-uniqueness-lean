import R5StableResult
import DS5Edited
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Unified Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Fields
variable {Ω Λ : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Λ]
    {P : Measure Ω} {Q : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 l} {a : Index}
    (D : MarkedPRM a P F) (E : MarkedPRM a Q G)

open DS5.Edited
variable {D E} [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q]
    {g : Λ × Point → ℝ} {u : Ω × Point → ℝ} {I : ℝ≥0 → Λ → ℝ} {J : ℝ≥0 → Ω → ℝ}
    {R : Ω → Λ} {B : ℝ≥0 → Ω → ℝ}

def PreservesAE (P : Measure Ω) (Q : Measure Λ) (R : Ω → Λ) :=
  ∀ ⦃p : Λ → Prop⦄, (∀ᵐ z ∂Q, p z) → ∀ᵐ ω ∂P, p (R ω)

def Replaced (D : MarkedPRM a P F) (E : MarkedPRM a Q G)
    (R : Ω → Λ) (u : Ω × Point → ℝ) (B : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, (E.N (R ω) = D.N ω ∧ ∀ t, B t ω = 0) ∨
    ∃ (p p' : Point), p'.1 = p.1 ∧ E.N (R ω) + Measure.dirac p = D.N ω + Measure.dirac p' ∧
      ∀ t, B t ω = if p.1 ≤ t then u (ω,p') - u (ω,p) else 0

omit [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] in
theorem edited_values (hR : PreservesAE P Q R) (rep : Replaced D E R u B)
    (hu : MarkedPredictable F u) (he : ∀ᵐ ω ∂P, ∀ p, g (R ω,p) = u (ω,p)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ t,
      primitive a (E.N (R ω)) (fun p => g (R ω,p)) n t =
        primitive a (D.N ω) (fun p => u (ω,p)) n t + B t ω := by
  filter_upwards [he,rep,D.finite_on_exhaustion,hR E.finite_on_exhaustion] with ω e h hn hn'
  simp only [e]
  rcases h with ⟨eq,hz⟩ | ⟨p,p',ht,edit,hb⟩
  · exact Eventually.of_forall fun _ _ => by simp [eq,hz]
  have hh := primitive_edit a hn hn' (H:=fun p => u (ω,p))
    (hu.measurable.comp (measurable_const.prodMk measurable_id)) ht edit
  filter_upwards [hh] with n h' t
  rw [h' t,hb t]

omit [F.IsRightContinuous] in
theorem edited_integrals (hR : PreservesAE P Q R) (rep : Replaced D E R u B)
    (he : ∀ᵐ ω ∂P, ∀ p, g (R ω,p) = u (ω,p))
    (hi : Compensated E g I) (hj : Compensated D u J) :
    ∀ᵐ ω ∂P, ∀ t, I t (R ω) = J t ω + B t ω := by
  have atN (N : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (N:ℝ≥0), I t (R ω) = J t ω + B t ω := by
    obtain ⟨j,hj',h1⟩ := ucp_subsequence (P:=Q) (T:=(N:ℝ≥0))
      (f:=fun n t ω => primitive a (E.N ω) (fun p => g (ω,p)) n t)
      (g:=I) (hi.isIntegral N)
    obtain ⟨k,hk,h2⟩ := ucp_subsequence (P:=P) (T:=(N:ℝ≥0))
      (f:=fun n t ω => primitive a (D.N ω) (fun p => u (ω,p)) (j n) t)
      (g:=J) (fun ε hε => (hj.isIntegral N ε hε).comp hj'.tendsto_atTop)
    filter_upwards [hR h1,h2,edited_values hR rep hj.predictable he] with ω hm hn e
    intro t ht
    have ha := real_limit (f:=fun i => primitive a (E.N (R ω)) (fun p => g (R ω,p)) (j i) t)
      (x:=I t (R ω)) (hm.mono fun _ h => h t ht)
    have hb := real_limit (f:=fun i => primitive a (D.N ω) (fun p => u (ω,p)) (j (k i)) t)
      (x:=J t ω) (hn.mono fun _ h => h t ht)
    exact tendsto_nhds_unique
      ((ha.comp hk.tendsto_atTop).congr'
        (((hj'.tendsto_atTop.comp hk.tendsto_atTop).eventually e).mono fun _ h => h t))
      (hb.add_const (B t ω))
  filter_upwards [ae_all_iff.mpr atN] with ω hw
  intro t
  obtain ⟨N,hN⟩ := exists_nat_ge t
  exact hw N t hN

theorem edited_exists (hR : PreservesAE P Q R) (rep : Replaced D E R u B)
    (he : ∀ᵐ ω ∂P, ∀ p, g (R ω,p) = u (ω,p))
    (hi : Compensated E g I) (hu : MarkedPredictable F u) :
    ∃ J, Compensated D u J ∧ ∀ᵐ ω ∂P, ∀ t, I t (R ω) = J t ω + B t ω := by
  have cost : LocalCost a P u := by
    intro t
    filter_upwards [hR (hi.localCost t),he] with ω h e
    simpa only [spent,budget,e] using h
  obtain ⟨J,hJ,-⟩ := (D.exists_compensated_iff hu).mpr cost
  exact ⟨J,hJ,edited_integrals hR rep he hi hJ⟩

end DotCM.Fields
#check @DotCM.Fields.edited_values
#print axioms DotCM.Fields.edited_values
#check @DotCM.Fields.edited_integrals
#print axioms DotCM.Fields.edited_integrals
#check @DotCM.Fields.edited_exists
#print axioms DotCM.Fields.edited_exists
