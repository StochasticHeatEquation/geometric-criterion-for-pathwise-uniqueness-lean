import Unified.Local17.FromHit
import Unified.Local17.ProcessInterface
import Unified.Local17.CompactTests
import Unified.Local17.WeakBorel

/-! Application-facing entry point. The endpoint ρ=1/2 remains possible.
The power solution, stochastic estimates and hit-cover estimates are inputs.
The radius, log exponent, normalization, positivity and eigenrelations are
outputs. No assumption on the sign of k+ρ-1 is used. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

universe v

def wide (μ : FM) := moment μ 128 ^ (1/4:ℝ) * (1 + moment μ 1) ^ (-8:ℝ)

theorem restore_V : restoreZero 0 V = wide := by
  funext μ
  by_cases h : μ = 0
  · rw [h, restoreZero_zero,wide,moment_zero,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),zero_mul]
  exact (restoreZero_val V ⟨μ,h⟩).trans (weight_formula _)

def spectralHolder (Φ : FM → ℝ) (S θ : ℝ) :=
  ∀ μ ν, |Φ μ - Φ ν| ≤ S * (1 + moment μ 128 + moment ν 128) ^ (1/2:ℝ) *
    moment (variation μ ν) 128 ^ θ

theorem restore_osc {f : State → ℝ} {θ S : ℝ} (h : Osc (modulus Y cost θ) f S) :
    spectralHolder (restoreZero 0 f) S θ := by
  have lift (μ : FM) : ∃ x, state x = μ := by
    by_cases e : μ = 0
    · exact ⟨none,e.symm⟩
    exact ⟨some ⟨μ,e⟩,rfl⟩
  have ext (g : State → ℝ) (x) : restoreZero 0 g (state x) = extZero g x := by
    cases x <;> simp [state,extZero]
  intro μ ν
  obtain ⟨x,rfl⟩ := lift μ
  obtain ⟨y,rfl⟩ := lift ν
  have e (x) : moment (state x) 128 = extZero Y x := by rw [← ext,restore_Y]
  rw [ext,ext,e,e,mul_assoc]
  exact h x y

variable {K : Law} {α k b M C : ℝ}

theorem kernel_bridge_control [∀ t, IsMarkovKernel (K t)]
    (heat : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ)
    (sem : ∀ t u, K u ∘ₖ K t = K (t+u)) (z : scaling K k)
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (hm : 0 < M)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (aux : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ μ ∉ box Y Z M,
      act (transition K k b) (auxWeight Y Z u) μ ≤ b ^ (3/2:ℝ) * auxWeight Y Z u μ)
    (sm : Smoothing (transition K k b) V (modulus Y cost (1/8)))
    (vague : testSmoothing (transition K k b) (1/8)) (access : zoomAccess K k b)
    (hit : shortHits K k b) (hc : 0 ≤ C) (sc : shortControl K k b C)
    {B D : ℝ} (hB : 0 < B) (hd : 0 < D)
    {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {H : Set Ω} (ph : 0 < p.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → FM}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ B * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, p.real (A n i) ≤ B * (act (full K k b))^[n] wide (x n i))
    (weights : ∀ n i, wide (x n i) ≤ D) :
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    radiusLimit (transition K k b) r ∧ r ∈ Ico (b ^ (1/2:ℝ)) 1 ∧
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    (∃ F, discreteLimit K k b r (1/8) F ∧ positiveBoxes (restoreZero 0 F) ∧
      @Measurable State ℝ (borel State) inferInstance F ∧
      ∃ S, 0 ≤ S ∧ spectralHolder (restoreZero 0 F) S (1/8)) ∧
    ∃ G : FM → ℝ, Measurable G ∧ @Measurable FM ℝ (borel FM) inferInstance G ∧ G 0 = 0 ∧
      (∀ μ, 0 ≤ G μ ∧ G μ ≤ wide μ) ∧ (∀ μ, μ ≠ 0 → 0 < G μ) ∧
      (⨆ μ : State, G μ.val / wide μ.val) = 1 ∧ positiveBoxes G ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s G μ = s ^ ρ * G μ := by
  rw [← restore_V] at events weights
  obtain ⟨rad,hr,hρ,e,⟨F,lim,pf⟩,G,mg,gz,gn,norm,pg,eg⟩ :=
    from_hit_control hb heat z sem hm off aux sm vague access hit hc sc hB hd ph cover num events weights
  obtain ⟨S,hs,osc⟩ := lim.2.2.2.1
  have bound (μ : State) : G μ.val ≤ V μ := by
    have u := norm.bound (weight_pos yp zn (1/4) 8) μ
    simpa only [abs_of_nonneg (gn μ.val),one_mul] using u
  refine ⟨rad,hr,hρ,e,⟨F,lim,pf,weak_measurable_state lim.2.1,S,hs,restore_osc osc⟩,
    G,mg,weak_measurable mg,gz,fun μ => ⟨gn μ,?_⟩,fun μ h => positive_state pg ⟨μ,h⟩,?_,pg,eg⟩
  · by_cases h : μ = 0
    · rw [h,gz,← restore_V,restoreZero_zero]
    exact (bound ⟨μ,h⟩).trans_eq (weight_formula ⟨μ,h⟩)
  · let _ : Nonempty State := inhabited_state
    have a := norm.eq
    unfold weightedNorm at a
    simp_rw [abs_of_nonneg (gn _)] at a
    rw [← restore_V]
    simp only [restoreZero_val]
    exact a

theorem physical_bridge_control (starts : ∀ μ, atStart.{v} K α μ)
    (ck : ∀ μ t s, K (t+s) μ = (K t μ).bind (K s)) (z : scaling K k)
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (hm : 0 < M)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (aux : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ μ ∉ box Y Z M,
      act (transition K k b) (auxWeight Y Z u) μ ≤ b ^ (3/2:ℝ) * auxWeight Y Z u μ)
    (sm : Smoothing (transition K k b) V (modulus Y cost (1/8)))
    (vague : testSmoothing (transition K k b) (1/8)) (access : zoomAccess K k b)
    (hit : shortHits K k b) (hc : 0 ≤ C) (sc : shortControl K k b C)
    {B D : ℝ} (hB : 0 < B) (hd : 0 < D)
    {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {H : Set Ω} (ph : 0 < p.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → FM}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ B * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, p.real (A n i) ≤ B * (act (full K k b))^[n] wide (x n i))
    (weights : ∀ n i, wide (x n i) ≤ D) :
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    radiusLimit (transition K k b) r ∧ r ∈ Ico (b ^ (1/2:ℝ)) 1 ∧
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    (∃ F, discreteLimit K k b r (1/8) F ∧ positiveBoxes (restoreZero 0 F) ∧
      @Measurable State ℝ (borel State) inferInstance F ∧
      ∃ S, 0 ≤ S ∧ spectralHolder (restoreZero 0 F) S (1/8)) ∧
    ∃ G : FM → ℝ, Measurable G ∧ @Measurable FM ℝ (borel FM) inferInstance G ∧ G 0 = 0 ∧
      (∀ μ, 0 ≤ G μ ∧ G μ ≤ wide μ) ∧ (∀ μ, μ ≠ 0 → 0 < G μ) ∧
      (⨆ μ : State, G μ.val / wide μ.val) = 1 ∧ positiveBoxes G ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s G μ = s ^ ρ * G μ := by
  obtain ⟨markov,_,sem,_,heat⟩ := state_interface starts ck z
  let _ : ∀ t, IsMarkovKernel (K t) := markov
  exact kernel_bridge_control heat sem z hb hm off aux sm vague access hit hc sc hB hd ph
    cover num events weights

theorem physical_bridge (starts : ∀ μ, atStart.{v} K α μ)
    (ck : ∀ μ t s, K (t+s) μ = (K t μ).bind (K s)) (z : scaling K k)
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (hm : 0 < M)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (aux : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ μ ∉ box Y Z M,
      act (transition K k b) (auxWeight Y Z u) μ ≤ b ^ (3/2:ℝ) * auxWeight Y Z u μ)
    (sm : Smoothing (transition K k b) V (modulus Y cost (1/8)))
    (vague : testSmoothing (transition K k b) (1/8)) (access : zoomAccess K k b)
    (hit : shortHits K k b) (hc : 0 ≤ C) (sq : shortSquares K k b C)
    {B D : ℝ} (hB : 0 < B) (hd : 0 < D)
    {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {H : Set Ω} (ph : 0 < p.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → FM}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ B * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, p.real (A n i) ≤ B * (act (full K k b))^[n] wide (x n i))
    (weights : ∀ n i, wide (x n i) ≤ D) :
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    radiusLimit (transition K k b) r ∧ r ∈ Ico (b ^ (1/2:ℝ)) 1 ∧
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    (∃ F, discreteLimit K k b r (1/8) F ∧ positiveBoxes (restoreZero 0 F) ∧
      @Measurable State ℝ (borel State) inferInstance F ∧
      ∃ S, 0 ≤ S ∧ spectralHolder (restoreZero 0 F) S (1/8)) ∧
    ∃ G : FM → ℝ, Measurable G ∧ @Measurable FM ℝ (borel FM) inferInstance G ∧ G 0 = 0 ∧
      (∀ μ, 0 ≤ G μ ∧ G μ ≤ wide μ) ∧ (∀ μ, μ ≠ 0 → 0 < G μ) ∧
      (⨆ μ : State, G μ.val / wide μ.val) = 1 ∧ positiveBoxes G ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s G μ = s ^ ρ * G μ := by
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have law := fun s hs μ => (starts μ).heat s hs
  exact physical_bridge_control starts ck z hb hm off aux sm vague access hit (Real.sqrt_nonneg C)
    (fun _ _ lim => short_bound bi lim law hc sq) hB hd ph cover num events weights

end Unified.Local17.Physical

#check Unified.Local17.Physical.wide
#print axioms Unified.Local17.Physical.wide
#check Unified.Local17.Physical.restore_V
#print axioms Unified.Local17.Physical.restore_V
#check Unified.Local17.Physical.spectralHolder
#print axioms Unified.Local17.Physical.spectralHolder
#check Unified.Local17.Physical.restore_osc
#print axioms Unified.Local17.Physical.restore_osc
#check Unified.Local17.Physical.kernel_bridge_control
#print axioms Unified.Local17.Physical.kernel_bridge_control
#check Unified.Local17.Physical.physical_bridge_control
#print axioms Unified.Local17.Physical.physical_bridge_control
#check Unified.Local17.Physical.physical_bridge
#print axioms Unified.Local17.Physical.physical_bridge
