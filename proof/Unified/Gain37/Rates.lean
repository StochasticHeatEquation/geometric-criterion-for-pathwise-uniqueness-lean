import Unified.Gain37.Ordinary

/-! Convert a bound on all ordinary pairs into a kernel inequality, with
one fee for all states and both families of times at the fixed depth. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Gain37
open ManyLog Local16 Local17.Physical
universe u
variable {α γ : ℝ} {w : Windows} {d : Data α γ}
    {e : Errors.{u} α γ w} {p : ℕ → Pair.{u} α γ}
set_option maxHeartbeats 1800000

def price (y r z : ℝ) := (Metric.ball y r).indicator (fun _ => z⁻¹)

theorem price_obs (y r z : ℝ) (μ : FiniteMeasure ℝ) :
    Laplace30.obs (price y r z) μ = ManyLog.ball μ y r / z := by
  rw [Laplace30.obs,price,integral_indicator measurableSet_ball,setIntegral_const,
    smul_eq_mul,ball_eq,div_eq_mul_inv]
  rfl

theorem price_meas (y r z : ℝ) : Measurable (Laplace30.payoff (price y r z)) := by
  have h : Laplace30.obs (price y r z) = fun μ => ManyLog.ball μ y r / z :=
    funext (price_obs y r z)
  have m : Measurable (Laplace30.obs (price y r z)) := by
    rw [h]
    exact (VisitPair.meas_mass (B:=Ioo (y-r) (y+r)) measurableSet_Ioo).div_const _
  exact m.neg.exp

theorem short_error {p : Pair.{u} α γ} {K : Family} {v r z y fee : ℝ}
    (real : OnDriver p K)
    (go : ∀ o : Ordinary.{u} α γ, o.realizes p.coef.ξ p.coef.A →
      LaplaceBound o w v r z y fee) :
    Hit27.ShortError (K v.toNNReal) (price y r z) v (exponentA α γ) w.lap fee := by
  intro μ ν
  obtain ⟨X,x,hx,lx⟩ := real (μ+ν)
  obtain ⟨Y,a,hy,ly⟩ := real μ
  have pair := VisitPair.pair_of_paths (b:=p.coef) hx hy
  let o : Ordinary.{u} α γ :=
    { Ω := p.Ω, P := p.P, F := p.F, input := p.input, coef := p.coef
      base := μ, inc := ν, X := X, Y := Y, x := x, y := a, upper := hx, lower := hy
      order := pair.ord.mono fun _ h t _ => h t }
  have mx := (pair.ax v.toNNReal).mono (p.F.le _) le_rfl
  have my := (pair.ay v.toNNReal).mono (p.F.le _) le_rfl
  have mp := (price_meas y r z).aestronglyMeasurable (μ:=p.P.map (X v.toNNReal))
  have mq := (price_meas y r z).aestronglyMeasurable (μ:=p.P.map (Y v.toNNReal))
  have mass : Laplace30.mass ν = (ν.mass:ℝ) := by
    rw [Laplace30.mass,measureReal_def,← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  unfold Laplace30.delta Laplace30.value
  rw [← lx,← ly,integral_map mx.aemeasurable mp,integral_map my.aemeasurable mq,mass]
  simp only [Laplace30.payoff,price_obs]
  exact go o ⟨rfl,rfl⟩

def BothShort (d : Data α γ) (w : Windows) (K : Family) (i : ℕ) (fee : ℝ) :=
  ∀ y : ℝ, |y| ≤ 2 →
    (∀ l : ℕ, 1 ≤ l → l ≤ w.J d i →
      let v := (l:ℝ)*w.Δ d i
      Hit27.ShortError (K v.toNNReal) (price y (w.R*w.r i/4) (w.η d i))
        v (exponentA α γ) w.lap fee) ∧
    (∀ l < w.J d i,
      let v := 2*tau (w.u i)-(l:ℝ)*w.Δ d i
      Hit27.ShortError (K v.toNNReal) (price y (3*w.R*w.r i/4) (w.η d i^2))
        v (exponentA α γ) w.lap fee)

theorem both_short {K : ℕ → Family} (real : ∀ n, OnDriver (p n) (K n)) {i : ℕ}
    (small : Small p (e.upper d i)) :
    Fees p (fun n => BothShort d w (K n) i) := by
  obtain ⟨fee,nn,t,ev⟩ := both_fee small
  refine ⟨fee,nn,t,?_⟩
  filter_upwards [ev] with n hn
  intro y hy
  constructor
  · intro l hl hJ
    exact short_error (w:=w) (real n) fun o ho => (hn y hy o ho).1 l hl hJ
  · intro l hJ
    exact short_error (w:=w) (real n) fun o ho => (hn y hy o ho).2 l hJ

end Unified.Gain37
