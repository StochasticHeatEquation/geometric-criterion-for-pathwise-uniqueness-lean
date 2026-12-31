import Point14
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable [IsProbabilityMeasure μ] {R b : ℝ}
    (s j₀ w b₀ f : Polynomial ℝ) (hj : j₀.eval 0 = 0)
local notation "dV" => boxVol μ D.T R a b
local notation "AA" => suiteOf s j₀ w b₀ f hj
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

def TimeFace (T : ℝ) (φ ds : Test) (x h : ℝ) :=
  (∀ t ∈ Icc 0 T, HasDerivAt (fun r => φ r x h) (ds t x h) t) ∧
  φ 0 x h = 0 ∧ φ T x h = 0 ∧ Integrable (fun r => ds r x h) (clockVol T)

theorem time_face (φ ds : Test) (i : ℕ) (x h : ℝ)
    (mφ : Measurable (fun t => φ t x h)) (K : ℝ) (hf : ∀ t, |φ t x h| ≤ K)
    (face : TimeFace D.T φ ds x h)
    (m : Mean μ D i (rawTest P D ha A x h)
      (fun t o => generator P D ha A ρ ((t,o),x,h)))
    (iu : Integrable (fun z => tu P D ha A i ds (z,x,h)) (ST μ D.T)) :
    Integrable (fun z => tv P D ha A ρ i φ (z,x,h)) (ST μ D.T) ∧
    (∫ z, tu P D ha A i ds (z,x,h) ∂ST μ D.T) =
      ∫ z, tv P D ha A ρ i φ (z,x,h) ∂ST μ D.T := by
  have iv : Integrable (fun z => tv P D ha A ρ i φ (z,x,h)) (ST μ D.T) := by
    refine (bounded_product (m.int.const_mul (posH a h)) (mφ.comp measurable_fst)
      K (fun _ => hf _)).congr ?_
    filter_upwards with z
    rcases z with ⟨t,o⟩
    rw [tv_eq]
    simp only [Function.uncurry,Function.comp_apply,gate]
    split <;> ring
  refine ⟨iv,(integral_prod _ iu).trans (Eq.trans ?_ (integral_prod _ iv).symm)⟩
  simp only [tu_eq,tv_eq]
  exact time_slice μ D.hT (posH a h) (stop D i)
    (fun t => φ t x h) (fun t => ds t x h)
    (rawTest P D ha A x h) (fun t o => generator P D ha A ρ ((t,o),x,h))
    face.1 face.2.1 face.2.2.1 face.2.2.2 m.int m.eq

theorem inner_negative (φ ds : Test) (i : ℕ) (σ : ℝ) (sign : P.ShapeSign AA σ)
    (pos : ∀ t x h, 0 ≤ φ t x h)
    (mφ : ∀ x h, Measurable (fun t => φ t x h)) (K : ℝ) (hf : ∀ t x h, |φ t x h| ≤ K)
    (face : ∀ᵐ y ∂(space R).prod (cut a b), TimeFace D.T φ ds y.1 y.2)
    (m : ∀ᵐ y ∂(space R).prod (cut a b), Mean μ D i (rawTest P D ha AA y.1 y.2)
      (fun t o => generator P D ha AA ρ ((t,o),y)))
    (good : ∀ᵐ z ∂ST μ D.T, RegularNow D ρ z)
    (ih : Integrable (hv P D ha AA ρ i σ φ) dV)
    (it : Integrable (tu P D ha AA i ds) dV)
    (ix : Integrable (xv P D ha AA ρ i φ) dV) :
    (∫ p, hv P D ha AA ρ i σ φ p + tu P D ha AA i ds p + xv P D ha AA ρ i φ p ∂dV) ≤ 0 := by
  unfold boxVol
  rw [integral_prod_symm (fun p => hv P D ha AA ρ i σ φ p + tu P D ha AA i ds p +
    xv P D ha AA ρ i φ p) ((ih.add it).add ix)]
  apply integral_nonpos_of_ae
  filter_upwards [face,m,ih.prod_left_ae,it.prod_left_ae,ix.prod_left_ae] with y e n h t r
  obtain ⟨v,eq⟩ := time_face P ha AA φ ds i y.1 y.2 (mφ _ _) K (fun t => hf t _ _) e n t
  have ht : Integrable (fun z => hv P D ha AA ρ i σ φ (z,y) + tu P D ha AA i ds (z,y))
      (ST μ D.T) := h.add t
  have hv' : Integrable (fun z => hv P D ha AA ρ i σ φ (z,y) + tv P D ha AA ρ i φ (z,y))
      (ST μ D.T) := h.add v
  have eq' : (∫ z, tu P D ha AA i ds (z,y) ∂ST μ D.T) =
      ∫ z, tv P D ha AA ρ i φ (z,y) ∂ST μ D.T := eq
  have vv : Integrable (fun z => tv P D ha AA ρ i φ (z,y)) (ST μ D.T) := v
  rw [integral_add ht r,integral_add h t,eq',← integral_add h vv,← integral_add hv' r]
  exact integral_nonpos_of_ae (good.mono fun z hz =>
    three_sign P ha s j₀ w b₀ f hj σ sign φ pos i (z,y) hz)
