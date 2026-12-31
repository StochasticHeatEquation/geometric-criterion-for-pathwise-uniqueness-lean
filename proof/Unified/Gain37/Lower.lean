import Unified.Gain37.Read
import DotBias6.Sequence

/-! L53 returns a lower bound with Terminals and Visits in physical units.
The finite error profiles in the counterexample diagonal pay these exact requests. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog ManySamples Local16 Local17.Physical
universe u v
variable {α γ L : ℝ} {W : Windows} {d : Data α γ} {N : ℕ}
    {e : Errors.{u} α γ W} {p : ℕ → Pair.{u} α γ}

theorem down {a b ε m : ℝ} (hm : 0 < m) (h : |1*max 0 (a-b)/m| < ε) :
    a - ε*m ≤ b := by
  rw [one_mul] at h
  exact sub_le_comm.mp ((le_max_right _ _).trans
    ((div_le_iff₀ hm).mp ((le_abs_self _).trans h.le)))

theorem terminals (h : Small p (e.many d N)) : Terminals W.lap N p := by
  have hs : Small p (e.terminals N) :=
    h.restrict (fun _ hq => List.mem_append.mpr (.inl hq))
  exact fun _ hε => Small.terminals (e:=e) hs hε

theorem visits (h : Small p (e.many d N)) : Visits d W N p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  intro i hi y hy o ho
  constructor
  · intro hs
    have hq : e.observe i ∈ e.many d N :=
      e.visits_mem d hi List.mem_cons_self
    exact down (p n).m_pos (hn _ hq o y hy ⟨ho,hs⟩)
  · intro hs l hl
    have hq : e.repeatVisit d i ⟨l,hl⟩ ∈ e.many d N :=
      e.visits_mem d hi (List.mem_cons.mpr (.inr (List.mem_ofFn.mpr ⟨⟨l,hl⟩,rfl⟩)))
    exact down (p n).m_pos (hn _ hq o y hy ⟨ho,hs⟩)

theorem many_original (d : Data α γ) (hL : 0 < L) (short : ShortBalls.{u} α γ L)
    (anc : LocalizedAncestorSum.{u} d L) (two : TwoVisits.{u} α γ) :
    ∃ W : Windows, ∃ e : Errors.{u} α γ W, ∃ c : ℝ, 0 < c ∧ Many d W e c := by
  obtain ⟨W,rfl,_,one,two',c,hc,sum⟩ := many_samples_original d hL anc two
  let err := VisitPair.ToMany.errors (W:=W) one two' (short_profiles (W:=W) short)
  refine ⟨W,err,c,hc,?_⟩
  filter_upwards [sum] with N hN
  intro p K hp small paid
  obtain ⟨r,_,hr,lo⟩ := hN.2 p K hp small (terminals paid) (visits paid)
  exact ⟨r,hr,Eventually.of_forall lo⟩

theorem entropy (d : Data α γ) : LowEntropy.{u} d := by
  intro p K hp ε he
  have h := DotBias6.maximal_mass_tendsto
    (Ω:=fun n => (p n).Ω) (m:=fun n => (p n).space)
    (F:=fun n => (p n).F) (P:=fun n => (p n).P)
    (hP:=fun n => (p n).prob) (hF:=fun n => (p n).complete) (hR:=fun n => (p n).rc)
    (Z:=fun n => (p n).D) (k:=K) (d:=fun n => (p n).m) (G:=d.G) (T:=2)
    (fun n => (p n).martingale) (fun n => (p n).nonneg d.admissible)
    (fun n => (p n).cadlag) (fun n => (p n).initial) hp.low hp.diverges
    (fun n => (p n).m_pos) hp.mass he
  simp only [Pair.mass_eq] at h
  exact h

theorem sample_upper (d : Data α γ) (w : Windows) (e : Errors.{0} α γ w)
    (rad : Radius d.admissible d.ρ) : SampleUpper d w e := by
  intro p J hp sm
  apply ManyLog.upper_real d w p
  apply read_limit d rad w p J hp
  intro K real
  filter_upwards [sm] with i hi
  exact both_short real hi

/-- The only three upstream estimates in this application are the
ordinary short-Laplace family on balls, localized ancestors, and two visits. -/
theorem log_small (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ)
    (hL : 0 < L) (short : ShortBalls.{0} α γ L)
    (anc : LocalizedAncestorSum.{0} d L) (two : TwoVisits.{0} α γ) :
    LogGain.{0} α γ d.C d.G := by
  obtain ⟨w,e,c,hc,m⟩ := many_original d hL short anc two
  exact ManyLog.log_gain d w e hc m
    (sample_upper d w e (radius_of_return d.admissible r)) (entropy d)

end Unified.Gain37
