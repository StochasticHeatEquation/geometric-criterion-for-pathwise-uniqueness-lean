import Unified.ManyLog.Balance
import Unified.DotTakeover.G23Sampling
import Unified.Local16.RegBoundsActual
import Unified.Local16.StrongRegularInput
import Unified.Local16.GapMeasure
import Unified.Local16.MassBias
import Unified.Local17.Realization

/-! Actual original regularized pair, physical sampling convention and output.
The probability spaces and the noises may vary with the counterexample index. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.ManyLog
open Unified.Local16 Unified.Local17.Physical G23.Sampling
universe w v

def exponentA (α γ : ℝ) := powerIndex α γ + 1/2

/-- The return condition is on the actual power law from δ₀. -/
def Return (α γ ρ : ℝ) : Prop :=
  ∃ K : Law, actualLaw.{v} K α γ ∧ ∃ c C h₀ : ℝ, 0 < c ∧ c ≤ C ∧
    0 < h₀ ∧ h₀ < 1 ∧ ∀ h ∈ Ioc (0:ℝ) h₀,
    let δ₀ : FiniteMeasure ℝ := ⟨Measure.dirac (0:ℝ),inferInstance⟩
    let q := ∫ μ : FiniteMeasure ℝ,
      (let z := h^(-powerIndex α γ) * moment μ h
       z * Real.exp (-z)) ∂K (1-h).toNNReal δ₀
    c * h^ρ ≤ q ∧ q ≤ C * h^ρ

/-- Numeric parameters. No strict exclusion of α=2, αγ=1 or a=1. -/
structure Data (α γ : ℝ) where
  ρ : ℝ
  σ : ℝ
  b : ℝ
  C : ℝ
  G : ℝ
  admissible : RootAux.Admissible α γ
  rho_pos : 0 < ρ
  rho_lt : ρ < 1/2
  subcritical : powerIndex α γ + ρ < 1
  sigma_pos : 0 < σ
  sigma_lt : σ < ρ
  sigma_k : 2*σ + powerIndex α γ/2 < 1
  b_pos : 0 < b
  room₁ : 0 < b / exponentA α γ - exponentA α γ - 1 + σ
  room₂ : 0 < 1/2 - b*(1-1/exponentA α γ)
  C_pos : 0 < C
  G_pos : 0 < G

variable {α γ : ℝ}
namespace Data
variable (d : Data α γ)
include d in
theorem k_half : 1/2 ≤ powerIndex α γ := by
  have ha := zero_lt_one.trans d.admissible.lower
  have hn := d.admissible.upper
  have hj := d.admissible.low
  have hd := sub_pos.mpr (mul_lt_of_lt_one_right ha d.admissible.sub)
  exact (le_div_iff₀ (by positivity : 0 < 2*(α-α*γ))).mpr (by nlinarith)
include d in
theorem a_one : 1 ≤ exponentA α γ := by
  unfold exponentA
  linarith [d.k_half]
include d in
theorem a_pos : 0 < exponentA α γ := zero_lt_one.trans_le d.a_one

theorem a_lt_b : exponentA α γ < d.b := by
  have hb : 1 < d.b / exponentA α γ := by
    linarith [d.a_one,d.room₁,d.sigma_lt,d.rho_lt]
  exact (one_lt_div d.a_pos).mp hb
end Data

/-- The very same input and regularized scheme occur twice. In the marked
branch the index is in (1,2), and in the white branch A is the full line. -/
structure Ordinary (α γ : ℝ) where
  Ω : Type w
  [space : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  F : Filtration ℝ≥0 space
  [complete : F.IsComplete P]
  [rc : F.IsRightContinuous]
  input : ClockRoot.Driver P F α
  coef : Strong.Fixed α
  base : FiniteMeasure ℝ
  inc : FiniteMeasure ℝ
  X : Paths.Process Ω
  Y : Paths.Process Ω
  x : Paths.Field Ω
  y : Paths.Field Ω
  upper : SchemePath input coef.scheme γ (base+inc) X x
  lower : SchemePath input coef.scheme γ base Y y
  order : ∀ᵐ ω ∂P, ∀ t ≤ (2:ℝ≥0), (Y t ω).toMeasure ≤ (X t ω).toMeasure

attribute [instance] Ordinary.space Ordinary.prob Ordinary.complete Ordinary.rc

structure Pair (α γ : ℝ) extends Ordinary.{w} α γ where
  m : ℝ
  m_pos : 0 < m
  π₀ : FiniteMeasure ℝ
  π_prob : π₀.mass = 1
  inc_eq : inc = m.toNNReal • π₀

def heat (μ : FiniteMeasure ℝ) (v x : ℝ) :=
  ∫ y, heatKernel v (x-y) ∂μ.toMeasure
def ball (μ : FiniteMeasure ℝ) (x r : ℝ) :=
  μ.toMeasure.real (Ioo (x-r) (x+r))

namespace Ordinary
variable (p : Ordinary.{w} α γ)
def gap (t : ℝ) (ω : p.Ω) := gapState p.X p.Y t.toNNReal ω

def lowerAt (t : ℝ) (ω : p.Ω) := p.Y t.toNNReal ω
def upperAt (t : ℝ) (ω : p.Ω) := p.X t.toNNReal ω
def realizes (ξ : ℝ) (A : Set ℝ) := p.coef.ξ = ξ ∧ p.coef.A = A

theorem weak {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {x : Paths.Field Ω}
    {L : ClockRoot.Driver P F α} {c : SHEClosed.Conditional.Scheme α}
    (hx : SchemePath L c γ μ X x) : Paths.WeakData P F α μ X x := by
  cases L with
  | white W => exact SHEClosed.Actual.Tight.Series.WhitePath.data hx
  | marked N => exact SHEClosed.Actual.Tight.Series.MarkedPath.data hx

/-- The strong maps give order on all times even though only order up
to two is requested in the data. This is used solely by the entropy adapter. -/
theorem strong_order {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {x y : Paths.Field Ω}
    {L : ClockRoot.Driver P F α} (c : Strong.Fixed α) (ha : RootAux.Admissible α γ)
    (hx : SchemePath L c.scheme γ (μ+ν) X x) (hy : SchemePath L c.scheme γ μ Y y) :
    ∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure := by
  have le : μ.toMeasure ≤ (μ+ν).toMeasure := by
    rw [FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl
  cases L with
  | white W =>
    obtain ⟨ρ,hρ,K,hK,f,hf,hr,r⟩ := Strong.white_regular_input.{w} c.regular ha
    obtain ⟨_,spec⟩ := r W
    obtain ⟨_,_,_,ex,_⟩ := spec (μ+ν)
    obtain ⟨_,_,_,ey,ord⟩ := spec μ
    filter_upwards [(ex hx).1,(ey hy).1,ord (μ+ν) le] with ω hX hY ho t
    rw [← hY t,← hX t]
    exact ho t
  | marked N =>
    obtain ⟨ρ,hρ,K,hK,f,hf,hr,r⟩ := Strong.marked_regular_input.{w} _ c.regular ha
    obtain ⟨_,spec⟩ := r N
    obtain ⟨_,_,_,ex,_⟩ := spec (μ+ν)
    obtain ⟨_,_,_,ey,ord⟩ := spec μ
    filter_upwards [(ex hx).1,(ey hy).1,ord (μ+ν) le] with ω hX hY ho t
    rw [← hY t,← hX t]
    exact ho t
end Ordinary

namespace Pair
variable (p : Pair.{w} α γ)
def D := ratio p.X p.Y p.m
def Q := Bias.law p.P p.D 2
def M (t : ℝ≥0) (ω : p.Ω) := massDifference p.X p.Y ω t
def piBall (t x r : ℝ) (ω : p.Ω) := ball (p.gap t ω) x r / p.M t.toNNReal ω
def gain (K : ℝ) := ∫ ω, min K (Real.log (p.D 2 ω)) ∂p.Q

/-- The unbounded second moment is compared as a nonnegative integral. -/
def Box (C : ℝ) : Prop :=
  heat p.base 64 0 ≤ C ∧
  (∫⁻ y : ℝ, ENNReal.ofReal (y^2) ∂p.π₀.toMeasure) ≤ ENNReal.ofReal C

theorem initial_mass : ((p.base+p.inc).mass : ℝ) - (p.base.mass:ℝ) = p.m := by
  have hπ : p.π₀ univ = 1 := p.π_prob
  rw [p.inc_eq]
  simp only [FiniteMeasure.mass,FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,
    Pi.smul_apply,smul_eq_mul,hπ,mul_one,NNReal.coe_add,Real.coe_toNNReal _ p.m_pos.le]
  ring

theorem martingale : Martingale p.D p.F p.P := by
  have hx := (regularized_bounds p.upper (B:=(p.base+p.inc).mass) le_rfl).1.heat.martingale
  have hy := (regularized_bounds p.lower (B:=p.base.mass) le_rfl).1.heat.martingale
  have eq : p.D = p.m⁻¹ • (fun t ω => massDifference p.X p.Y ω t) := by
    funext t ω
    simp only [D,ratio,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [eq]
  exact (hx.sub hy).smul _

theorem initial : ∀ᵐ ω ∂p.P, p.D 0 ω = 1 := by
  filter_upwards [(Ordinary.weak p.upper).initial,(Ordinary.weak p.lower).initial] with ω hx hy
  rw [D,ratio,massDifference,hx,hy,p.initial_mass,div_self p.m_pos.ne']

theorem cadlag : ∀ᵐ ω ∂p.P, IsCadlag (fun t => p.D t ω) := by
  have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
  filter_upwards [(Ordinary.weak p.upper).cadlag,(Ordinary.weak p.lower).cadlag] with ω hx hy
  exact ((hx.continuous_comp hm).sub (hy.continuous_comp hm)).continuous_comp
    (continuous_id.div_const p.m)

theorem nonneg (ha : RootAux.Admissible α γ) :
    ∀ᵐ ω ∂p.P, ∀ t, 0 ≤ p.D t ω :=
  ratio_nonneg (Ordinary.strong_order p.coef ha p.upper p.lower) p.m_pos

theorem law_probability (ha : RootAux.Admissible α γ) : IsProbabilityMeasure p.Q :=
  Bias.probability p.martingale (p.nonneg ha) p.initial 2

theorem mass_eq (t : ℝ≥0) (ω : p.Ω) : p.m * p.D t ω = p.M t ω := by
  unfold D ratio M
  exact mul_div_cancel₀ _ p.m_pos.ne'
end Pair

/-- Output for L22. K,z are fixed before d. Both regularization thresholds
are chosen before any start, probability space, path or common driver. -/
def LogGain (α γ C G : ℝ) : Prop :=
  ∃ K z : ℝ, 2 < K ∧ 0 < z ∧ z < 1 ∧
    ∀ d : ℝ, 0 < d → d ≤ z → ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
    ∀ p : Pair.{w} α γ, Within δ R p.coef.ξ p.coef.A → p.Box C →
      d ≤ p.m → p.m ≤ z → G ≤ p.gain K

structure Sampling (d : Data α γ) (p : ℕ → Pair.{w} α γ) (K : ℕ → ℝ) : Prop where
  increasing : Monotone K
  diverges : Tendsto K atTop atTop
  mass : Tendsto (fun n => (p n).m) atTop (𝓝 0)
  boxes : ∀ n, (p n).Box d.C
  low : ∀ n, (p n).gain (K n) < d.G
  offset : Tendsto (fun n => (p n).coef.ξ) atTop (𝓝 0)
  exhausts : ∀ R : ℝ, ∀ᶠ n in atTop, Icc (-R) R ⊆ (p n).coef.A

def MaxSmall (p : ℕ → Pair.{w} α γ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (p n).Q.real
      {ω | ∃ t ≤ (2:ℝ≥0), ε < (p n).M t ω}) atTop (𝓝 0)

end Unified.ManyLog
