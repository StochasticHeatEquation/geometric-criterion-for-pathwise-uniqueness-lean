import R5Short
open MeasureTheory SheTheorem Unified Group01.SuccessWeights
open scoped NNReal ENNReal
noncomputable section
namespace RectangleScreen
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {U : Paths.Process Ω} {b r k K L θ : ℝ} {N : ℕ}

open Localized Local16 Finset
universe v
theorem transition_integrable (ad : Adapted F U) (hb : 0 < b) (hb' : b < 1)
    {i : ℕ} {u y : ℝ}
    (gm : Integrable ((stepEvent U b k L K θ u y i).indicator (fun _ => (1:ℝ))) P)
    (hp : ∀ᵐ z ∂P.restrict (atBox U b k L u y i),
      b^r ≤ (P[(stepEvent U b k L K θ u y i).indicator (fun _ => (1:ℝ)) |
        F (clock b u i)]) z) :
    ∀ᵐ z ∂P.restrict (prefixEvent (tests U b k L K θ u y) i),
      b^r ≤ prob P F b u (tests U b k L K θ u y) i z := by
  have sub : stepEvent U b k L K θ u y i ⊆ tests U b k L K θ u y (i+1) := by
    intro z hz
    refine ⟨hz.1,Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_⟩
    have h := hz.2 n hn (u-b^(i+1)) ⟨sub_le_sub_left
      (pow_le_pow_of_le_one hb.le hb'.le (Nat.le_succ i)) _,le_rfl⟩
    rw [sub_sub_cancel] at h
    have t : 0 ≤ Rtest U b k u y n i z :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => heatKernel_nonneg _ _)
    have l := (le_abs_self _).trans ((div_le_iff₀ (by positivity : 0 < 1+Rtest U b k u y n i z)).mp h)
    rw [mul_comm (K*_)] at l
    exact (sub_le_iff_le_add'.mp l)
  have a : (stepEvent U b k L K θ u y i).indicator (fun _ => (1:ℝ)) ≤ᵐ[P]
      hit (tests U b k L K θ u y) (i+1) := by
    filter_upwards with z
    by_cases hz : z ∈ stepEvent U b k L K θ u y i
    · simp only [hit,Set.indicator_of_mem hz,Set.indicator_of_mem (sub hz),le_refl]
    rw [Set.indicator_of_notMem hz]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have e := condExp_mono (m:=F (clock b u i)) gm
    ((integrable_const _).indicator (F.le _ _ (tests_meas ad hb hb' k L K θ u y (i+1)))) a
  apply ae_restrict_of_ae_restrict_of_subset (t:=atBox U b k L u y i)
  · intro z hz
    cases i with
    | zero => exact hz 0 le_rfl
    | succ j => exact (hz _ le_rfl).1
  filter_upwards [hp,ae_restrict_of_ae e] with z hz he using hz.trans he
def Scale (Q : QLaw) (α γ j q k r : ℝ) : Prop :=
  ∀ b L ε : ℝ, 0 < b → b < 1 → 0 < L → 0 < ε →
    (∀ ν : FiniteMeasure ℝ, (ν : Measure ℝ) ∈ box (2*L) → 8*b^r ≤ ret Q b L ε ν) →
    ∃ K : ℝ, 0 < K ∧ ∀ μ : FiniteMeasure ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {U : Paths.Process Ω} {f : Paths.Field Ω} {d : ClockRoot.Driver P F α}
        {ξ : ℝ} {hξ : 0 < ξ} {A : Set ℝ} {ho : A.OrdConnected}
        {hbnd : α < 2 → Bornology.IsBounded A} {hf : α = 2 → A = Set.univ},
      ξ ≤ ξ₀ → Set.Icc (-R) R ⊆ A →
      SchemePath d (.regularized ξ hξ A ho hbnd hf) γ μ U f →
        ∀ u y : ℝ, 1 ≤ u → u ≤ 2 → |y| ≤ 1 → ∀ i < N,
          let θ := b^(q*(1-j/2)/α/(2*q))
          let E := stepEvent U b k L K θ u y i
          ∀ᵐ z ∂P.restrict (atBox U b k L u y i),
            b^r ≤ (P[E.indicator (fun _ => (1:ℝ)) | F (clock b u i)]) z

set_option maxHeartbeats 1300000
theorem rectangle_from_dependencies {Q : QLaw} {α γ j q k ρ r β : ℝ}
    (hα : 1 < α) (hj : 1 ≤ j) (hq : j < q) (hqa : q < α) (hα' : α ≤ 2)
    (hk : 0 ≤ k) (hρ : 0 < ρ) (hr : ρ < r) (hr' : r < 1-k)
    (ha : 2*(k+1/2) < β) (hβ : β < 3-2*r)
    {μ : FiniteMeasure ℝ} (hμ : μ ≠ 0)
    (interior : Interior Q ρ) (short : Short.{v} α γ j q)
    (good : Scale.{v} Q α γ j q k r) :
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
  have init := initial_of_short (by linarith : 0 < α) (by linarith : j < 2)
    (by linarith : 0 < q) μ short
  obtain ⟨M,hM,mom⟩ := init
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
  obtain ⟨ξ₀,R,hξ₀,trans⟩ := g μ N hn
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
    have gp := trans hξ' hA sol (t e) (x e) a.le b' c' i hi
    let E := stepEvent U b k L K θ (t e) (x e) i
    by_cases gm : Integrable (E.indicator (fun _ => (1:ℝ))) P
    · exact transition_integrable ad hb hb' gm gp
    · have w : P[E.indicator (fun _ => (1:ℝ)) | F (clock b (t e) i)] = 0 :=
        condExp_of_not_integrable gm
      apply ae_restrict_of_ae_restrict_of_subset (t:=atBox U b k L (t e) (x e) i)
      · intro z hz
        cases i with
        | zero => exact hz 0 le_rfl
        | succ j => exact (hz _ le_rfl).1
      filter_upwards [gp] with z hz
      change b^r ≤ P[E.indicator (fun _ => (1:ℝ)) | F (clock b (t e) i)] z at hz
      rw [w,Pi.zero_apply] at hz
      exact False.elim ((not_le.mpr (by positivity : 0 < b^r)) hz)
  · intro e
    obtain ⟨a,b',c'⟩ := coord e
    obtain ⟨mi,me⟩ := mom sol a b' c'
    exact base L l sol a b' c' mi me b k hb
  · exact fun e z hz => successful hb hb' hK.le ht.le ht' lp.le (coord e).1.le hz
#print axioms rectangle_from_dependencies
end RectangleScreen
