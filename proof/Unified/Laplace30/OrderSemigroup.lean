import Unified.Laplace30.OrderPropagation

/-! Preservation of the Laplace order under the original transition
operator. No measurability or semigroup hypothesis on the family of
solutions indexed by the deterministic initial vector is needed. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open SHEUnified.R3 (Start)
open Unified.Theory14.Dual (Model)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder.Lattice
open Theory13 (laplace)

variable {D : Finset ℤ} {l α γ ξ : ℝ} {e x y : Profile} {T S : ℝ≥0}
    {Ω Λ Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Θ]
    {P : Measure Ω} {R : Measure Λ} {M : Measure Θ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] [IsProbabilityMeasure M]
    {A : Ω → Profile} {B : Λ → Profile}
    {X : Profile → ℝ → Ω → Profile} {Z : Profile → ℝ → Θ → Profile}

omit [IsProbabilityMeasure P] in
theorem Evolution.obs (h : Evolution P D l ξ γ α e T X) (hx : x ∈ cone D) :
    Observation D P (X x T) :=
  ⟨(h.law x hx).obs T ⟨T.coe_nonneg,le_rfl⟩,(h.law x hx).positive T ⟨T.coe_nonneg,le_rfl⟩⟩

def Inputs (P : Measure Ω) (D : Finset ℤ) (l ξ α γ : ℝ) (e : Profile) (T : ℝ≥0)
    (X : Profile → ℝ → Ω → Profile) : Prop :=
  ∃ (hl : 0 < l) (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hu : γ < 1) (he : ∀ i ∈ D, e i = 0 ∨ e i = 1),
    0 < T ∧ Evolution P D l ξ γ α e T X ∧
    ∀ (f : Start D) (n : ℕ), DualDynkin (model (represents_kappa hξ ha ha' hg hu)
      hl ha e he n) T f

omit [IsProbabilityMeasure P] in
theorem Inputs.evolution (h : Inputs P D l ξ α γ e T X) : Evolution P D l ξ γ α e T X := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := h
  exact h

theorem Inputs.sum (h : Inputs P D l ξ α γ e T X)
    (hx : x ∈ cone D) (hy : y ∈ cone D) :
    Dominates D l (P.prod P) P (fun z => X x T z.1 + X y T z.2) (X (x+y) T) := by
  obtain ⟨hl,hξ,ha,ha',hg,hu,he,ht,hx',hd⟩ := h
  intro w hw
  rw [(hx'.obs hx).separate (hx'.obs hy) hl hw]
  exact (lattice_dual_of_dynamics hl hξ ha ha' hg hu ht e he ⟨w,hw⟩ hx'
    (hd ⟨w,hw⟩)).2 x hx y hy

/-- The approximating mixtures are the unmodified killed dual laws. -/
theorem Inputs.approx (h : Inputs P D l ξ α γ e T X) (f : Start D) :
    ∃ G : ℕ → Profile → ℝ,
      (∀ n, Measurable (G n)) ∧
      (∀ n x, x ∈ cone D → ‖G n x‖ ≤ 1) ∧
      (∀ x ∈ cone D, Tendsto (fun n => G n x) atTop (𝓝 (forward P D l T X f.val x))) ∧
      (∀ n, ∃ (L : Model D) (C : Space L → Profile),
        Observation D (Q L) C ∧ G n = blend D l (Q L) C) := by
  obtain ⟨hl,hξ,ha,ha',hg,hu,he,ht,hx',hd⟩ := h
  have hκ := represents_kappa hξ ha ha' hg hu
  let L := model hκ hl ha e he
  choose V W hv _ using fun n => canonical_transform (L n) ht f
  let C (n) := fun ω => V n f (T,ω)
  have hc (n) : Observation D (Q (L n)) (C n) :=
    ⟨((hv n).adapted f T).mono (Filtration.le _ _) le_rfl,
      ae_of_all _ (fun _ i _ => ((hv n).nonnegative f _ i).1)⟩
  refine ⟨fun n => blend D l (Q (L n)) (C n),fun n => (hc n).blend_meas l,
    fun n _ hx => (hc n).blend_bound hl hx,?_,fun n => ⟨L n,C n,hc n,rfl⟩⟩
  have eq (n) : blend D l (Q (L n)) (C n) = dualValue (L n) T f (V n) := by
    funext x
    unfold blend dualValue C laplace Theory14.Dual.laplace
    simp only [neg_mul]
    rfl
  intro x hx
  simp_rw [eq]
  have ha0 : 0 < α := zero_lt_one.trans ha
  have hg0 := lt_of_lt_of_le (by positivity : 0 < 1/α) hg
  obtain ⟨B,hB,hb⟩ := power_exp_bound hl ha0
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let K := (T:ℝ) * l * D.card * B
  have hK : 0 ≤ K := by unfold K; positivity
  let δ := η / (K+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : l * (D.card * (δ * B)) * (T:ℝ) < η := by
    have hlt : δ * (K+1) = η := div_mul_cancel₀ _ (by positivity)
    calc
      _ = δ*K := by unfold K; ring
      _ < _ := by nlinarith
  filter_upwards [hκ.uniform_remainder hξ ha ha' hg0 hu hδ] with n hn
  have comp := comparison_of_dynamics (L:=L n) ha' hξ hg hu ht hκ hx' f (hd f n)
  exact (error_bound comp (hv n) hx (hx'.law x hx).positive hδ hB hb hn).trans_lt hsmall

theorem Observation.integral_limit (a : Observation D P A) {G : ℕ → Profile → ℝ}
    {g : Profile → ℝ} (hm : ∀ n, Measurable (G n))
    (hb : ∀ n x, x ∈ cone D → ‖G n x‖ ≤ 1)
    (hc : ∀ x ∈ cone D, Tendsto (fun n => G n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ z, G n (A z) ∂P) atTop (𝓝 (∫ z, g (A z) ∂P)) ∧
    Integrable (fun z => g (A z)) P := by
  have m (n) := ((hm n).comp a.meas).aestronglyMeasurable (μ:=P)
  have b (n) : ∀ᵐ z ∂P, ‖G n (A z)‖ ≤ (1:ℝ) := a.pos.mono fun _ hz => hb n _ hz
  have c : ∀ᵐ z ∂P, Tendsto (fun n => G n (A z)) atTop (𝓝 (g (A z))) :=
    a.pos.mono fun _ hz => hc _ hz
  refine ⟨tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) m
    (integrable_const _) b c, Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae
      atTop m c) 1 ?_⟩
  filter_upwards [ae_all_iff.mpr b,c] with z hz hcz
  exact le_of_tendsto hcz.norm (Eventually.of_forall hz)

theorem Dominates.transition (h : Dominates D l P R A B)
    (a : Observation D P A) (b : Observation D R B)
    {e' : Profile} {ξ' α' γ' : ℝ} (hs : Inputs M D l ξ' α' γ' e' S Z) (f : Start D) :
    let G := forward M D l S Z f.val
    Integrable (fun z => G (A z)) P ∧ Integrable (fun z => G (B z)) R ∧
      (∫ z, G (A z) ∂P) ≤ ∫ z, G (B z) ∂R := by
  obtain ⟨G,hm,hb,hc,rep⟩ := hs.approx f
  obtain ⟨hl,_⟩ := hs
  obtain ⟨ca,ia⟩ := a.integral_limit hm hb hc
  obtain ⟨cb,ib⟩ := b.integral_limit hm hb hc
  refine ⟨ia,ib,le_of_tendsto_of_tendsto' ca cb ?_⟩
  intro n
  obtain ⟨L,C,hC,eC⟩ := rep n
  rw [eC]
  exact h.blend_le a b hC hl

/-- The first two coordinates have product law. The third start is
their deterministic sum. The continuation time and its driver space
may differ from those on the first interval. -/
theorem Inputs.propagate (ht : Inputs P D l ξ α γ e T X)
    (hs : Inputs M D l ξ α γ e S Z) (f : Start D)
    (hx : x ∈ cone D) (hy : y ∈ cone D) :
    let G := forward M D l S Z f.val
    Integrable (fun z => G (X x T z.1 + X y T z.2)) (P.prod P) ∧
      Integrable (fun z => G (X (x+y) T z)) P ∧
      (∫ z, G (X x T z.1 + X y T z.2) ∂P.prod P) ≤
        ∫ z, G (X (x+y) T z) ∂P :=
  (ht.sum hx hy).transition ((ht.evolution.obs hx).add (ht.evolution.obs hy))
    (ht.evolution.obs (x:=x+y) (fun i hi => add_nonneg (hx i hi) (hy i hi))) hs f

end Unified.Laplace30.DualOrder.Lattice
