import Unified.Local16.RegularChange
import Unified.Local16.Normalized
import Unified.Local16.Passage
import Unified.Local16.Bracket
import Unified.Local16.SourceTail

/-! Stable branch of mass-change.tex and mass-change-proof.tex at 25b7dffd.
The only noise is the original common PRM. All event tests use the original
filtration. T is arbitrary and may be specialized to two. -/
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

structure StableMassChange (D : MarkedPRM a P F) (X Y : Paths.Process Ω)
    (T : ℝ≥0) (Z : ℝ≥0 → Ω → ℝ) (Q : Measure Ω)
    (R : Ω → ℝ≥0 → ℝ → ℝ) (L : ℝ≥0 → Ω → ℝ) (K : ℝ≥0 → Ω → ℝ) : Prop where
  density : Martingale Z F P
  initial : ∀ᵐ ω ∂P, Z 0 ω = 1 ∧ ∀ t, 0 ≤ Z t ω
  probability : IsProbabilityMeasure Q
  original : ∀ B, MeasurableSet[F 0] B → Q B = P B
  lower : ∀ᵐ ω ∂Q, ∃ b : ℝ, 0 < b ∧ ∀ t ≤ T, b ≤ massDifference X Y ω t ∧
    b ≤ Function.leftLim (massDifference X Y ω) t
  heat : ∀ s t, s < t → t ≤ T → ∀ B : Set Ω, MeasurableSet[F s] B →
    ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ ω in B, normalized X Y t f ω ∂Q) =
        ∫⁻ ω in B, normalized X Y s (heatBorel ((t:ℝ)-s) f) ω ∂Q
  passage : ∀ s ≤ T, ∀ B : Set Ω, MeasurableSet[F s] B → ∀ r : ℝ, 0 ≤ r →
    Q (B ∩ {ω | ∃ t ∈ Icc s T, massDifference X Y ω t < r * massDifference X Y ω s}) ≤
      ENNReal.ofReal r * Q B
  predictable : Measurable[F.predictable.prod (borel ℝ)]
    (fun p : (ℝ≥0 × Ω) × ℝ => R p.1.2 p.1.1 p.2)
  nonneg : ∀ ω s y, 0 ≤ R ω s y
  finite : ∀ᵐ ω ∂Q, amplitudeClock a R 0 T ω < ∞
  constants : 0 < c₁ a ∧ c₁ a ≤ c₂ a
  decomposition : ∀ t ≤ T, ∀ ω, log (Z t ω) = L t ω + c₁ a * K t ω
  martingale : Martingale L F Q
  start : ∀ᵐ ω ∂Q, L 0 ω = 0
  square : ∀ t, MemLp (L t) 2 Q
  jumps : ∀ᵐ ω ∂Q, IsCadlag (fun t => L t ω) ∧
    (∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
      L p.1 ω - Function.leftLim (fun r => L r ω) p.1 =
        log (1 + p.2.2 * R ω p.1 p.2.1)) ∧
    (∀ t : ℝ≥0, 0 < t → t ≤ T → (∀ p : Point, p.1 = t → D.N ω {p} = 0) →
      L t ω = Function.leftLim (fun r => L r ω) t) ∧
    ∀ t : ℝ≥0, 0 < t → t ≤ T → Function.leftLim (fun r => L r ω) t ≤ L t ω
  bracket_pred : Measurable[F.predictable] (fun p : ℝ≥0 × Ω => c₂ a * K p.1 p.2)
  bracket_zero : ∀ ω, c₂ a * K 0 ω = 0
  bracket_paths : ∀ᵐ ω ∂Q, Continuous (fun t => c₂ a * K t ω) ∧ Monotone (fun t => c₂ a * K t ω)
  bracket : Martingale (fun t ω => (L t ω)^2 - c₂ a * K t ω) F Q
  tail : ∀ s t, s ≤ t → t ≤ T → ∀ B : Set Ω, MeasurableSet[F s] B → ∀ z : ℝ,
    Q (B ∩ {ω | z < -(L t ω - L s ω) - (c₁ a/2)*(K t ω - K s ω)}) ≤
      ENNReal.ofReal (exp (-(c₁ a/c₂ a)*z)) * Q B
  compensator : ∀ f : ((ℝ≥0 × Ω) × ℝ × ℝ) → ℝ≥0∞,
    Measurable[F.predictable.prod inferInstance] f →
      (∫⁻ ω, ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω ∂Q) =
        ∫⁻ z, ENNReal.ofReal (1 + z.2.2.2 * R z.1 z.2.1 z.2.2.1) * f (rearrange z)
          ∂Q.prod ((intensity a).restrict (before T))
  overshoot : ∀ᵐ b : ℝ ∂volume, 0 < b → ∀ w : ℝ, 0 ≤ w →
    Q (firstOvershoot Z T b w) ≤ ENNReal.ofReal (exp (-(a.val-1)*w)) * Q (logHit Z T b)

theorem stable_mass_change [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := fun t => driftCorrected a Z R (min t T)
    let K := fun t ω => (amplitudeClock a R 0 (min t T) ω).toReal
    StableMassChange D X Y T Z Q R L K := by
  intro R Z Q L K
  obtain ⟨hm,h₀,hq,hinit,hl,hpass,hp,hn,hf,hc⟩ :=
    regularized_mass_change ha hA hξ hγ hx hy ho hd he T
  obtain ⟨_,hL,hs,h₂,hz,hpred,hpath,hbr⟩ := log_bracket ha hA hξ hγ hx hy ho hd he T
  refine ⟨hm,h₀,hq,hinit,hl,?_,hpass,hp,hn,hf.mono (fun _ h => h.1),log_constants a,
    ?_,hL,hs,h₂,?_,hpred,hz,hpath,hbr,?_,?_,first_overshoot_probability ha hA hξ hγ hx hy ho hd he T⟩
  · intro s t hst ht B hb f hfm
    exact (normalized_heat ha hA hξ hγ hx hy ho hd he hst ht hb hfm).2
  · intro t ht ω
    simp [L,K,driftCorrected,min_eq_left ht]
  · exact (log_actual ha hA hξ hγ hx hy ho hd he T).mono fun _ h => ⟨h.1,h.2.2⟩
  · intro s t hst ht B hb z
    simp only [L,K,min_eq_left ht,min_eq_left (hst.trans ht)]
    exact source_tail ha hA hξ hγ hx hy ho hd he hst ht hb z
  · intro f hfm
    have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    exact (bias_lift D hac (jumpFactor_pred ha hx hy) T hc hfm).2

end Unified.Local16
