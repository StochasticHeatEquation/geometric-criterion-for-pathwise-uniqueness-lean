import Two14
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


theorem ending {n : Ω → ℝ → Measure ℝ}
    (laws : ∀ᵐ o ∂μ, pathLaw P D (a:=a) n o) :
    ∀ᵐ p ∂dV, (win P D ha).Ending p := by
  let W := win P D ha
  filter_upwards [pull_path D (a:=a) μ R b laws] with p hp
  obtain ⟨ht,fin,hz,lm,ja,sq,safe,absorb,past,left⟩ := hp
  refine W.ending_cadlag p ht (D.rz _) (D.rm _) lm ja sq ?_
    (left _ (posH_pos ha _) _)
  intro t ht ht'
  have non : D.m (t,p.1.2) ≠ 0 := by
    intro e
    change 0 < ∫ y, P.weight (atH a p) p.2.1 y ∂D.m (t,p.1.2) at ht'
    simp [e] at ht'
  obtain ⟨now,prev⟩ := live_prefix safe absorb ht non
  constructor
  · intro r hr
    have hr' : r ∈ Icc 0 D.T := ⟨hr.1,hr.2.trans ht.2⟩
    letI := fin r hr'
    change 0 < D.Z p.1.2 r
    rw [hz r hr']
    exact witness_positive ha _ (now r hr)
  · intro r hr
    obtain ⟨hf,e⟩ := past r ⟨hr.1,hr.2.trans ht.2⟩
    exact ⟨_,witness_positive ha _ (prev r hr),e⟩

variable {φ dh ds dx dxx : Test} {K σ : ℝ}
theorem stopped_negative [IsSFiniteKernel D.m]
    (hab : a ≤ b) (hr : 0 ≤ R) (test : TestBox a b R D.T φ dh ds dx dxx K)
    (sign : P.ShapeSign AA σ)
    (ver : ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a j T o)
    (good : ∀ᵐ z ∂ST μ D.T, RegularNow D (field u) z)
    (i : ℕ) (mean : TSlice P μ D a ha AA u R b i)
    (ia : Integrable (ca a σ φ dh) dV) (ib : Integrable (cb a ds) dV)
    (ic : Integrable (cc a dxx) dV) :
    (∫ p, hu P D ha AA i σ φ dh p + tu P D ha AA i ds p + xu P D ha AA i dxx p ∂dV) ≤ 0 := by
  have mφ : Measurable (lift φ : Point Ω → ℝ) :=
    test.meas.comp (show Measurable (fun p : Point Ω => (p.1.1,p.2)) by fun_prop)
  have mt (x h : ℝ) : Measurable (fun t => φ t x h) :=
    test.meas.comp (show Measurable (fun t : ℝ => (t,x,h)) by fun_prop)
  obtain ⟨ih,it,ix⟩ := left_integrable P D ha AA μ R b i σ φ dh ds dxx ia ib ic
  have g := good.mono fun _ h => h.good
  obtain ⟨jh,jx⟩ := right_two P ha AA (R:=R) hab σ φ K test.k mφ
    (Eventually.of_forall fun p => test.bd _ _ _) ver g i
  obtain ⟨e₁,e₂⟩ := two_eq P ha AA hab hr i test g ih ix jh jx
  have u₁ : Integrable (fun p => hu P D ha AA i σ φ dh p + tu P D ha AA i ds p) dV := ih.add it
  have v₁ : Integrable (fun p => hv P D ha AA (field u) i σ φ p + tu P D ha AA i ds p) dV := jh.add it
  rw [integral_add u₁ ix,integral_add ih it,e₁,e₂,← integral_add jh it,← integral_add v₁ jx]
  exact inner_negative P ha s j₀ w b₀ f hj φ ds i σ sign test.pos mt K test.bd
    (Eventually.of_forall fun _ => test.t _ _) mean good jh it jx
