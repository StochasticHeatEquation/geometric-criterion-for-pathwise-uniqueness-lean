import R5Inputs
open MeasureTheory SheTheorem Unified Group01.SuccessWeights
open scoped NNReal ENNReal
noncomputable section
namespace RectangleScreen
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {U : Paths.Process Ω} {b r k K L θ : ℝ} {N : ℕ}

open Localized Local16 Finset
universe v
set_option maxHeartbeats 1300000
theorem rectangle_weights {Q : QLaw} {α γ j q k ρ r β : ℝ}
    (hα : 1 < α) (hj : 1 ≤ j) (hq : j < q) (hqa : q < α) (hα' : α ≤ 2)
    (hk : 0 ≤ k) (hρ : 0 < ρ) (hr : ρ < r) (hr' : r < 1-k)
    (ha : 2*(k+1/2) < β) (hβ : β < 3-2*r)
    {μ : FiniteMeasure ℝ} (hμ : μ ≠ 0)
    (interior : Interior Q ρ) (short : InitialMoment.{v} α γ q μ)
    (good : GoodScale.{v} Q α γ j q k r) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    let h := b^N
    ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {U : Paths.Process Ω} {f : Paths.Field Ω} {d : ClockRoot.Driver P F α}
        {ξ : ℝ} {hξ : 0 < ξ} {A : Set ℝ} {ho : A.OrdConnected}
        {hbnd : α < 2 → Bornology.IsBounded A} {hf : α = 2 → A = Set.univ},
      ξ ≤ ξ₀ → Set.Icc (-R) R ⊆ A → SchemePath d (.regularized ξ hξ A ho hbnd hf) γ μ U f →
      ∃ w : Label h → Ω → ℝ, (∀ i, Measurable[F (t i-h.toNNReal)] (w i)) ∧
        (∀ i z, 0 ≤ w i z ∧ w i z ≤ h^(k+1/2)) ∧
        c ≤ (∫ z, ∑ i, w i z ∂P) ∧
        (∀ z e R, √h ≤ R → R ≤ 2 →
          ∑ i ∈ univ.filter (fun i => RectangleScreen.d t x e i ≤ R), w i z ≤ C*R^β) ∧
        ∀ j z, 0 < w j z →
          let V := U (t j - h.toNNReal) z
          zoom h k (x j) V ∈ box L ∧ ∀ i ≤ N,
            (b^i)^(-k) * Localized.heat V (127*b^i+h) (x j) ≤ C  := by
  obtain ⟨M,hM,mom⟩ := short
  obtain ⟨L₁,c₁,hL₁,hc₁,base⟩ := start.{v} hμ (hj.trans_lt hq) hM
  obtain ⟨L₂,retb⟩ := interior
  refine ⟨max L₁ L₂,lt_max_of_lt_left hL₁,?_⟩
  intro L hL
  have l := (le_max_left _ _).trans hL
  have lp := hL₁.trans_le l
  obtain ⟨ε,c₂,b₂,he,hc₂,hb₂,hret⟩ := retb L ((le_max_right _ _).trans hL)
  obtain ⟨b₃,hb₃,ratio⟩ := small_ratio hr hc₂
  refine ⟨min (1/2) (min b₂ b₃),by positivity,?_⟩
  intro b hb hb₀
  obtain ⟨hb1,hb0⟩ := le_min_iff.mp hb₀
  have hb' : b < 1 := by linarith
  obtain ⟨K,hK,g⟩ := good b L ε hb hb' lp he (fun ν hν =>
    (ratio b hb (le_min_iff.mp hb0).2).trans (hret b hb (le_min_iff.mp hb0).1 ν hν))
  let θ := b^(q*(1-j/2)/α/(2*q))
  have hq0 : 0 < q := by linarith
  have hα0 : 0 < α := by linarith
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ < 1 := Real.rpow_lt_one hb.le hb' (by
    have : 0 < 1-j/2 := by linarith
    positivity)
  obtain ⟨c,C,hc,hC,applyW⟩ := uniform_all.{v} hb hb' (hρ.trans hr) (by linarith) ha
    (by linarith) hβ hc₁ ((1+L)*Real.exp (K/(1-θ)))
  refine ⟨c,C,hc,hC,?_⟩
  intro N hn h
  obtain ⟨ξ₀,R,hξ₀,trans⟩ := g N hn
  refine ⟨ξ₀,R,hξ₀,?_⟩
  intro Ω m P ip F fr fc U f d ξ hξ A ho hbnd hf hξ' hA sol
  have ad : Adapted F U := by
    cases d with
    | white W => exact sol.data.adapted
    | marked D => exact sol.data.adapted
  have hh : 0 < h := pow_pos hb N
  have coord (e : Label h) : 1 < (t e:ℝ) ∧ (t e:ℝ) ≤ 2 ∧ |x e| ≤ 1 := by
    obtain ⟨a,b,c,d⟩ := coordinates hh e
    exact ⟨by linarith,by linarith,abs_le.mpr ⟨c,d⟩⟩
  apply applyW (P:=P) N hn F U (box L) (fun e => tests U b k L K θ (t e) (x e))
  · exact fun e i _ => tests_meas ad hb hb' k L K θ (t e) (x e) i
  · intro e i hi
    obtain ⟨a,b',c'⟩ := coord e
    obtain ⟨gm,gp⟩ := trans hξ' hA sol (t e) (x e) a.le b' c' i hi
    exact transition ad hb hb' gm gp
  · intro e
    obtain ⟨a,b',c'⟩ := coord e
    obtain ⟨mi,me⟩ := mom sol a b' c'
    exact base L l sol a b' c' mi me b k hb
  · exact fun e z hz => successful hb hb' hK.le ht.le ht' lp.le (coord e).1.le hz
#print axioms rectangle_weights
end RectangleScreen
