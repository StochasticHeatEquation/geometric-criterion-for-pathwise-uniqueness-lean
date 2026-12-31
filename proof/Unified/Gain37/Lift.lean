import Unified.Gain37.Lower
import Unified.Local16.StrongAssembleActual
import Unified.Local16.StrongJointActual

/-! A coupling of both starts at once transfers the law of the terminal
ratio. Neither the driving noise nor the biased probability is sampled
independently of the two solutions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog Local16 Couple
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u v
variable {α γ : ℝ}
set_option maxHeartbeats 1600000

theorem reference (ok : RootAux.Admissible α γ) (b : Strong.Fixed α)
    (μ ν : FiniteMeasure ℝ) :
    ∃ S : G23.JointLaw.Space.{0}, Core S.P ∧
      ∃ (D : ClockRoot.Driver S.P S.ℱ α) (X Y : Paths.Process S.Ω) (x y : Paths.Field S.Ω),
        SchemePath D b.scheme γ μ X x ∧ SchemePath D b.scheme γ ν Y y := by
  let M := fun i : Bool => if i then μ else ν
  by_cases h : α = 2
  · subst α
    obtain ⟨S,hS,W,X,x,okX,_⟩ := Strong.white_common M b ok
    exact ⟨S,hS,.white W,X true,X false,x true,x false,okX true,okX false⟩
  · let δ : Stable.Index := ⟨α,⟨ok.lower,lt_of_le_of_ne ok.upper h⟩⟩
    obtain ⟨S,hS,N,X,x,okX,_⟩ := Strong.marked_common M δ b ok
    exact ⟨S,hS,.marked N,X true,X false,x true,x false,okX true,okX false⟩

section
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Ξ : Type v} [l : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {J : Filtration ℝ≥0 l} [J.IsComplete Q] [J.IsRightContinuous]
    {X Y : Paths.Process Ω} {x y : Paths.Field Ω}
    {U V : Paths.Process Ξ} {a e : Paths.Field Ξ}
    {μ ν : FiniteMeasure ℝ} {b : Strong.Fixed α}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem push_equal {Γ : Type*} [MeasurableSpace Γ] {R : Measure Γ}
    {p : Γ → Ω} {q : Γ → Ξ} (hp : MeasurePreserving p R P) (hq : MeasurePreserving q R Q)
    {d : ℝ} (mP : Measurable (ratio X Y d 2)) (mQ : Measurable (ratio U V d 2))
    (up : ∀ᵐ ω ∂R, ∀ t, X t (p ω) = U t (q ω))
    (low : ∀ᵐ ω ∂R, ∀ t, Y t (p ω) = V t (q ω)) :
    P.map (ratio X Y d 2) = Q.map (ratio U V d 2) := by
  rw [← hp.map_eq,← hq.map_eq,Measure.map_map mP hp.measurable,Measure.map_map mQ hq.measurable]
  apply Measure.map_congr
  filter_upwards [up,low] with z hu hv
  simp only [Function.comp_apply,ratio,massDifference,hu 2,hv 2]

theorem pair_map (ok : RootAux.Admissible α γ)
    {D : ClockRoot.Driver P F α} {E : ClockRoot.Driver Q J α}
    (core : Core Q) (hx : SchemePath D b.scheme γ μ X x) (hy : SchemePath D b.scheme γ ν Y y)
    (hu : SchemePath E b.scheme γ μ U a) (hv : SchemePath E b.scheme γ ν V e)
    {d : ℝ} (mP : Measurable (ratio X Y d 2)) (mQ : Measurable (ratio U V d 2)) :
    P.map (ratio X Y d 2) = Q.map (ratio U V d 2) := by
  by_cases z : α = 2
  · subst α
    obtain ⟨W,hW⟩ := white_driver D rfl
    obtain ⟨B,hB⟩ := white_driver E rfl
    rw [eq_of_heq hW] at hx hy
    rw [eq_of_heq hB] at hu hv
    obtain ⟨Γ,m',R,hR,_,p,q,j⟩ := white_fiber W B core
    have xl := Strong.white_pull (b:=b) (W:=W) (V:=j.commonWhite)
      j.left (j.left_past F J) (fun _ => .refl _ _) hx
    have xr := Strong.white_pull (b:=b) (W:=B) (V:=j.commonWhite)
      j.right (j.right_past F J) j.white_agree hu
    have yl := Strong.white_pull (b:=b) (W:=W) (V:=j.commonWhite)
      j.left (j.left_past F J) (fun _ => .refl _ _) hy
    have yr := Strong.white_pull (b:=b) (W:=B) (V:=j.commonWhite)
      j.right (j.right_past F J) j.white_agree hv
    exact push_equal j.left j.right mP mQ
      (Strong.white_unique (b:=b) xl xr) (Strong.white_unique (b:=b) yl yr)
  · let δ : Stable.Index := ⟨α,⟨ok.lower,lt_of_le_of_ne ok.upper z⟩⟩
    obtain ⟨N,hN⟩ := marked_driver (δ:=δ) D rfl
    obtain ⟨B,hB⟩ := marked_driver (δ:=δ) E rfl
    have hD : D = ClockRoot.Driver.marked N := eq_of_heq hN
    have hE : E = ClockRoot.Driver.marked B := eq_of_heq hB
    rw [hD] at hx hy
    rw [hE] at hu hv
    obtain ⟨Γ,m',R,hR,_,p,q,j⟩ := jump_fiber N B core
    have xl := Strong.marked_pull (b:=b) (D:=N) (E:=j.commonJump)
      j.left (j.left_past F J) (fun _ => .refl _ _) hx
    have xr := Strong.marked_pull (b:=b) (D:=B) (E:=j.commonJump)
      j.right (j.right_past F J) j.jump_agree hu
    have yl := Strong.marked_pull (b:=b) (D:=N) (E:=j.commonJump)
      j.left (j.left_past F J) (fun _ => .refl _ _) hy
    have yr := Strong.marked_pull (b:=b) (D:=B) (E:=j.commonJump)
      j.right (j.right_past F J) j.jump_agree hv
    exact push_equal j.left j.right mP mQ
      (Strong.marked_unique (δ:=δ) (D:=j.commonJump) (b:=b) xl xr) (Strong.marked_unique (δ:=δ) (D:=j.commonJump) (b:=b) yl yr)
end

def pay (K z : ℝ) := (ENNReal.ofReal z).toReal * min K (Real.log z)

theorem gain_law (p : Pair.{u} α γ) (K : ℝ) :
    p.gain K = ∫ z, pay K z ∂p.P.map (p.D 2) := by
  have m : Measurable (p.D 2) := ((p.martingale.1 2).measurable).mono (p.F.le _) le_rfl
  have h : Measurable (pay K) :=
    measurable_id.ennreal_ofReal.ennreal_toReal.mul (measurable_const.min measurable_id.log)
  rw [Pair.gain,Pair.Q,Bias.law,integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),integral_map m.aemeasurable h.aestronglyMeasurable]
  rfl

theorem lower_universe (ok : RootAux.Admissible α γ) (p : Pair.{u} α γ) :
    ∃ q : Pair.{0} α γ, q.coef = p.coef ∧ q.m = p.m ∧ q.base = p.base ∧ q.π₀ = p.π₀ ∧
      ∀ K, p.gain K = q.gain K := by
  obtain ⟨S,hS,D,X,Y,x,y,hx,hy⟩ := reference ok p.coef (p.base+p.inc) p.base
  let q : Pair.{0} α γ :=
    { Ω := S.Ω, P := S.P, F := S.ℱ, input := D, coef := p.coef
      base := p.base, inc := p.inc, X := X, Y := Y, x := x, y := y,
      upper := hx, lower := hy,
      order := (Ordinary.strong_order p.coef ok hx hy).mono (fun _ h t _ => h t),
      m := p.m, m_pos := p.m_pos, π₀ := p.π₀, π_prob := p.π_prob, inc_eq := p.inc_eq }
  refine ⟨q,rfl,rfl,rfl,rfl,?_⟩
  have eq : p.P.map (p.D 2) = q.P.map (q.D 2) :=
    pair_map (b:=p.coef) (d:=p.m) ok hS p.upper p.lower hx hy
      ((p.martingale.1 2).measurable.mono (p.F.le _) le_rfl)
      ((q.martingale.1 2).measurable.mono (q.F.le _) le_rfl)
  intro K
  rw [gain_law, gain_law, eq]

theorem lift_log (ok : RootAux.Admissible α γ) {C G : ℝ}
    (small : LogGain.{0} α γ C G) : LogGain.{u} α γ C G := by
  obtain ⟨K,z,hK,hz,hz',both⟩ := small
  refine ⟨K,z,hK,hz,hz',?_⟩
  intro m hm hi
  obtain ⟨η,R,hη,hR,apply0⟩ := both m hm hi
  refine ⟨η,R,hη,hR,?_⟩
  intro p reg box lo up
  obtain ⟨q,hq,hqm,hb,hπ,eg⟩ := lower_universe ok p
  rw [eg]
  exact apply0 q (by rw [hq]; exact reg) (by rw [Pair.Box,hb,hπ]; exact box)
    (by rw [hqm]; exact lo) (by rw [hqm]; exact up)

end Unified.Gain37
