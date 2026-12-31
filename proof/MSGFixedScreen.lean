import MSGDiagonal
import Unified.Gain37.Fee
import Unified.DotTakeover.Ancestor.RawPhysicalShort30

/- Only the terminal tests at this N are consumed. The rate is chosen
   before the duration, center, realized kernel, physical starts or
   increment. Both the kernel and path versions use the same error. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples.FixedGrid
open Local16
open Local17.Physical (powerIndex)
open ManyLog (Data Pair Windows Errors h exponentA)
open Laplace30 (Terminal value delta mass)
open Laplace30.Coarse (windowTest)
open AncestorPhysical30 (pathF realized_price raw_of_relative)
open DotTakeover.Occupation (OriginalRelativeShort)
open DotTakeover.LocalizedAncestor (terminalTest terminal_literal loss_nonneg)
open DotTakeover.LocalizedAncestor.Many (liftPair scale_eq)
open DotTakeover.SampleUpper (ordinary_realized_kernel)
universe w
variable {α γ L e : ℝ} {N i : ℕ}
set_option maxHeartbeats 1500000

theorem terminal_window (N : ℕ) (k y : ℝ) :
    terminalTest N k y =
      windowTest (Metric.ball y (Real.sqrt (h N))) ((h N)^(k+1/2)) := by
  funext x
  rw [terminal_literal,scale_eq,windowTest]
  by_cases hx : x ∈ Metric.ball y (Real.sqrt (h N))
  · rw [indicator_of_mem hx,indicator_of_mem hx]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_div]

def Prices (p : Pair.{w} α γ) (L : ℝ) (N : ℕ) (e : ℝ) : Prop :=
  ∀ i ∈ Finset.Icc 3 N, ∀ y : ℝ, |y| ≤ 1 →
    ∀ K : ℝ≥0 → Terminal, Hit27.Realized p.input p.coef γ K →
      OriginalRelativeShort (K (h i).toNNReal)
        (windowTest (Metric.ball y (Real.sqrt (h N))) ((h N)^exponentA α γ))
        (h i) (exponentA α γ) L e

def PathsAt (p : Pair.{w} α γ) (L : ℝ) (N : ℕ) (e : ℝ) : Prop :=
  ∀ i ∈ Finset.Icc 3 N, ∀ y : ℝ, |y| ≤ 1 →
    ∀ μ ν : FiniteMeasure ℝ, ∀ X Y : Paths.Process p.Ω, ∀ v z : Paths.Field p.Ω,
      SchemePath p.input p.coef.scheme γ (μ+ν) X v →
      SchemePath p.input p.coef.scheme γ μ Y z →
        let T := (h i).toNNReal
        let J := Metric.ball y (Real.sqrt (h N))
        let ζ := (h N)^exponentA α γ
        0 ≤ pathF p.P Y T J ζ - pathF p.P X T J ζ ∧
        pathF p.P Y T J ζ - pathF p.P X T J ζ ≤
          pathF p.P Y T J ζ * (L*(h i)^(-exponentA α γ)*ν.toMeasure.real univ + e)

theorem prices_on_paths (ok : RootAux.Admissible α γ)
    {p : Pair.{w} α γ} (hp : Prices p L N e) : PathsAt p L N e := by
  intro i hi y hy μ ν X Y v z hx hy'
  have law := ordinary_realized_kernel ok p.input p.coef
  have zpos : 0 < (h N)^exponentA α γ := by unfold ManyLog.h; positivity
  have t : ((h i).toNNReal : ℝ) = h i :=
    Real.coe_toNNReal _ (by unfold ManyLog.h; positivity)
  have cost := hp i hi y hy _ law
  rw [← t] at cost
  rw [Real.toNNReal_coe] at cost
  have bound := raw_of_relative ok law measurableSet_ball zpos cost hx hy'
  rw [t] at bound
  exact bound

theorem prices_of_screen (ok : RootAux.Admissible α γ) {p : Pair.{w} α γ}
    (hs : ∀ i : ℕ, 3 ≤ i → i ≤ N → ∀ y : ℝ, |y| ≤ 1 →
      ∀ o : ManyLog.Ordinary.{w} α γ, o.realizes p.coef.ξ p.coef.A →
        loss o L (h i) (Real.sqrt (h N)) ((h N)^exponentA α γ) y e) :
    Prices p L N e := by
  intro i hi y hy K law μ ν
  constructor
  · have hn := loss_nonneg (A:=liftPair p) law (h i).toNNReal N (powerIndex α γ) y μ ν
    rw [terminal_window] at hn
    exact hn
  obtain ⟨X,v,hx,_⟩ := law (μ+ν)
  obtain ⟨Y,z,hy',_⟩ := law μ
  have pair := VisitPair.pair_of_paths (b:=p.coef) hx hy'
  let o : ManyLog.Ordinary.{w} α γ :=
    { Ω := p.Ω, P := p.P, F := p.F, input := p.input, coef := p.coef
      base := μ, inc := ν, X := X, Y := Y, x := v, y := z, upper := hx, lower := hy'
      order := pair.ord.mono fun _ ht t _ => ht t }
  obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
  have bound := hs i lo up y hy o ⟨rfl,rfl⟩
  have zpos : 0 < (h N)^exponentA α γ := by unfold ManyLog.h; positivity
  have mass_eq : mass ν = (ν.mass:ℝ) := by
    rw [mass,measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  rw [delta,realized_price ok law _ measurableSet_ball zpos hy',
    realized_price ok law _ measurableSet_ball zpos hx,mass_eq]
  simp only [pathF,Real.ball_eq_Ioo]
  exact bound

variable {p : ℕ → Pair.{w} α γ}

/-- The original single-grid hypothesis produces one physical error sequence.
In particular there is no assumption at a second N or at a second center. -/
theorem of_terminals (ok : RootAux.Admissible α γ) (t : Terminals L N p) :
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto (fun n => e n / (p n).m) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Prices (p n) L N (e n) ∧ PathsAt (p n) L N (e n) := by
  apply Gain37.capture (p:=p) (R:=fun n e => Prices (p n) L N e ∧ PathsAt (p n) L N e)
  intro ε hε
  filter_upwards [t ε hε] with n hn
  have hp := prices_of_screen (p:=p n) (N:=N) (L:=L) (e:=ε*(p n).m) ok hn
  exact ⟨hp,prices_on_paths ok hp⟩

theorem of_selected {d : Data α γ} {W : Windows} {E : Errors.{w} α γ W}
    {extra : ℕ → List G23.Sampling.Profile.{w+1}}
    (sel : Selected d W E extra p) (N : ℕ) :
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto (fun n => e n / (p n).m) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Prices (p n) W.lap N (e n) ∧ PathsAt (p n) W.lap N (e n) := by
  apply of_terminals d.admissible
  have h₁ : ManyLog.Small p (E.terminals N) :=
    (sel.many N).restrict fun _ hx => List.mem_append.mpr (.inl hx)
  exact fun ε hε => h₁.terminals hε

end Unified.ManySamples.FixedGrid
