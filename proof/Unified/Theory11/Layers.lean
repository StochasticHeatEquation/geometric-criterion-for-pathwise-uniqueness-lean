import Unified.Theory11.Budget
import Unified.Theory11.Limit

noncomputable section
open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {D : Finset ℤ} {P : Model D}
    {N : MarkedPRM α μ F} {X Y : Ω → Path D} {τ : Ω → WithTop ℝ≥0}
    {s t T : ℝ≥0} {δ ε M : ℝ}

lemma process_diff {f g k : Ω × Point → ℝ} (hf : MarkedPredictable F f)
    (hg : MarkedPredictable F g) (hk : MarkedPredictable F k)
    (af : MemLp f 2 (μ.prod (intensity α))) (ag : MemLp g 2 (μ.prod (intensity α)))
    (ak : MemLp k 2 (μ.prod (intensity α))) (he : k = f - g) (u : ℝ≥0) :
    N.process hf af u - N.process hg ag u =ᵐ[μ] N.process hk ak u := by
  have eq : N.predictableIntegral hk ak =
      N.predictableIntegral hf af - N.predictableIntegral hg ag := by
    unfold MarkedPRM.predictableIntegral
    rw [← map_sub]
    congr 1
    apply Subtype.ext
    subst k
    exact af.toLp_sub ag
  unfold MarkedPRM.process
  rw [eq]
  refine (condExp_sub ((Lp.memLp (N.predictableIntegral hf af)).integrable (by norm_num))
    ((Lp.memLp (N.predictableIntegral hg ag)).integrable (by norm_num)) _).symm.trans ?_
  exact condExp_congr_ae (Lp.coeFn_sub _ _).symm

def field (P : Model D) (s t : ℝ≥0) (ε M : ℝ) (i : ↥D) (X : Ω → Path D)
    (p : Ω × Point) := noise P s t ε M i (fun q => pre (X p.1) q.1 i) p.2

def velocity (P : Model D) (c : ℝ) (x : Path D) (r : WithTop ℝ≥0) (i : ↥D) (u : ℝ≥0) :=
  if ↑u ≤ r then drift P c (x u) i else 0

/-- One stopped layer in compensated form. The large-mark tail remains in
the drift. The compensated integral is the given PRM's L² integral. -/
structure Layer (P : Model D) (N : MarkedPRM α μ F) (ε M : ℝ)
    (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (X : Ω → Path D) : Prop where
  stop : IsStoppingTime F τ
  paths : ∀ᵐ ω ∂μ, IsCadlag (X ω)
  equation : ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ i : ↥D,
    ∃ (hp : MarkedPredictable F (field P s t ε M i X))
      (hg : MemLp (field P s t ε M i X) 2 (μ.prod (intensity α)))
      (Z : ℝ≥0 → Ω → ℝ), (∀ᵐ ω ∂μ, IsCadlag (fun u => Z u ω)) ∧
      (∀ u, Z u =ᵐ[μ] N.process (hp.stopped stop) (stopped_memLp stop hg) u) ∧
      (∀ᵐ ω ∂μ, ∀ u ∈ Icc s t,
        let V := velocity P (compensation α M) (X ω) (τ ω) i
        IntegrableOn V (Ioc s u) clock ∧
        Z u ω = X ω u i - X ω s i - ∫ v in Ioc s u, V v ∂clock)

theorem couple (hx : Layer P N δ M T τ X) (hy : Layer P N ε M T τ Y) :
    Coupled P N δ ε M T τ X Y := by
  refine ⟨hx.stop, hx.paths.and hy.paths, ?_⟩
  intro s t hs ht i
  obtain ⟨hp,hf,U,hu,he,heq⟩ := hx.equation s t hs ht i
  obtain ⟨hq,hg,V,hv,hd,heq'⟩ := hy.equation s t hs ht i
  let f := field P s t δ M i X
  let g := field P s t ε M i Y
  have hfg : MarkedPredictable F (f - g) := by
    let : MeasurableSpace ((ℝ≥0 × Ω) × ℝ × ℝ) := F.predictable.prod inferInstance
    unfold MarkedPredictable at hp hq
    exact hp.sub hq
  refine ⟨hfg,hf.sub hg,fun u => U u - V u,?_,?_,?_⟩
  · filter_upwards [hu,hv] with ω ha hb using ha.sub hb
  · intro u
    refine ((he u).sub (hd u)).trans (process_diff _ _ _ _ _ _ ?_ u)
    funext p
    by_cases hp' : p ∈ untilSet τ <;> simp [stopped,hp',gap,field]
  · filter_upwards [heq,heq'] with ω ha hb
    intro u h
    have hforce : force P (compensation α M) (X ω) (Y ω) (τ ω) i =
        velocity P (compensation α M) (X ω) (τ ω) i -
        velocity P (compensation α M) (Y ω) (τ ω) i := by
      funext v
      simp only [force,velocity,Pi.sub_apply]
      split <;> simp
    unfold residual
    rw [Pi.sub_apply,(ha u h).2,(hb u h).2,hforce]
    simp only [Pi.sub_apply]
    rw [integral_sub (ha u h).1 (hb u h).1]
    ring

theorem zero_layer (P : Model D) (N : MarkedPRM α μ F)
    (δ M : ℝ) (T : ℝ≥0) (hτ : IsStoppingTime F τ) : Layer P N δ M T τ 0 := by
  refine ⟨hτ,ae_of_all _ (fun _ => IsCadlag.const),?_⟩
  intro s t _ _ i
  have hz : field P s t δ M i (0 : Ω → Path D) = 0 := by
    funext p
    have h0 (u : ℝ≥0) : Function.leftLim (fun _ : ℝ≥0 => (0 : State D)) u = 0 :=
      (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ≥0 => (0 : State D)) (Iic u) u).leftLim_eq
    have hp0 : pre (0 : Path D) = 0 := funext h0
    simp [field,noise,hp0,P.zero]
  rw [hz]
  have hp : MarkedPredictable F (0 : Ω × Point → ℝ) := measurable_const
  have hf : MemLp (0 : Ω × Point → ℝ) 2 (μ.prod (intensity α)) := MemLp.zero
  refine ⟨hp,hf,0,ae_of_all _ (fun _ => IsCadlag.const),?_,?_⟩
  · intro u
    have h := process_diff (N := N) (hp.stopped hτ) (hp.stopped hτ) (hp.stopped hτ)
      (stopped_memLp hτ hf) (stopped_memLp hτ hf) (stopped_memLp hτ hf)
      (by rw [sub_self]; simp [stopped]) u
    rw [sub_self] at h
    exact h
  · filter_upwards with ω
    intro u _
    have hv : velocity P (compensation α M) (0 : Path D) (τ ω) i = 0 := by
      funext v
      unfold velocity
      split <;> simp [drift,heat,ext0,P.zero]
    simp [hv, IntegrableOn]

#print axioms couple
#print axioms zero_layer
/-- Both the uniform moment estimate and the Cauchy bound use the same
mesh. At δ = 0 this compares a given cap solution to its finite approximation. -/
theorem lower_cauchy (P : Model D) (N : MarkedPRM α μ F) (T : ℝ≥0) (M A : ℝ) :
    ∃ C : ℝ, ∀ {δ ε : ℝ} {τ : Ω → WithTop ℝ≥0} {X Y : Ω → Path D},
      0 ≤ δ → δ ≤ ε → ε < M →
      Layer P N δ M T τ X → Layer P N ε M T τ Y →
      (∀ᵐ ω ∂μ, X ω 0 = Y ω 0) →
      Integrable (fun ω => ‖X ω 0‖^2) μ → (∫ ω, ‖X ω 0‖^2 ∂μ) ≤ A →
      Budget μ X Y T (C * ∫ z in Ioo 0 ε, z ^ 2 ∂marks α) := by
  obtain ⟨B,hB⟩ := P.lip
  obtain ⟨L,_,h⟩ := global_budget P N T M hB
  refine ⟨L * (48 * D.card * ((T:ℝ) * ((B:ℝ)^2 / P.l^2 * P.l) * (L*A))), ?_⟩
  intro δ ε τ X Y hd he hM hx hy heq hi ha
  have hzero : Budget μ (0 : Ω → Path D) 0 T 0 := by
    refine ⟨0,⟨integrable_zero _ _ _,fun _ => le_rfl,?_⟩,?_⟩ <;> simp
  have hstart : Budget μ 0 X 0 A := by
    refine ⟨fun ω => ‖X ω 0‖^2,⟨hi,fun _ => sq_nonneg _,?_⟩,ha⟩
    filter_upwards with ω
    intro u hu
    have : u = 0 := le_antisymm hu bot_le
    simp [this]
  have hsize : Budget μ X 0 T (L*A) := by
    have hs := h (couple (zero_layer P N δ M T hx.stop) hx) hd le_rfl
      (he.trans_lt hM) A 0 hstart hzero
    simp only [mul_zero,add_zero] at hs
    obtain ⟨S,⟨h1,h2,h3⟩,h4⟩ := hs
    refine ⟨S,⟨h1,h2,?_⟩,h4⟩
    filter_upwards [h3] with ω hw
    intro u hu
    rw [dist_comm]
    exact hw u hu
  have hsame : Budget μ X Y 0 0 := by
    refine ⟨0,⟨integrable_zero _ _ _,fun _ => le_rfl,?_⟩,by simp⟩
    filter_upwards [heq] with ω hw
    intro u hu
    have : u = 0 := le_antisymm hu bot_le
    simp [this,hw]
  apply budget_mono (h (couple hx hy) hd he hM 0 (L*A) hsame hsize)
  let : NullSingletonClass (marks α) := by unfold marks; infer_instance
  unfold rate moment
  rw [setIntegral_congr_set (μ := marks α) (Ioo_ae_eq_Ioc (a := 0) (b := ε))]
  exact le_of_eq (by ring)

#print axioms lower_cauchy

end Unified.Theory11
