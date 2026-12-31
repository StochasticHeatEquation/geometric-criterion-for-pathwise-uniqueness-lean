import Group12Main.UnitPair
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical Unified.Local18
namespace SHEUnified.Group12.Increment
universe v

open SHEUnified.Group12.Drift (translated_heat)
variable {K : Law} {i : Option Stable.Index} {α γ b k t s : ℝ} {ν δ : FM}

def rescaled (K : Law) (k t : ℝ) : Law :=
  fun _ => (K 1).comap (focus t k 0) (focus_meas t k 0)

theorem focus_sum (t k : ℝ) (ν δ : FM) :
    focus t k 0 (ν+δ) = focus t k 0 ν + focus t k 0 δ := by
  apply Subtype.ext
  let g := fun z : ℝ => (z-0)/Real.sqrt t
  have mg : Measurable g := by unfold g; fun_prop
  change ENNReal.ofReal (t^(-k-1/2)) • (ν.toMeasure + δ.toMeasure).map g = _
  rw [Measure.map_add _ _ mg,smul_add]
  rfl

theorem focus_nonzero (ht : 0 < t) (k : ℝ) (nd : δ ≠ 0) : focus t k 0 δ ≠ 0 := by
  intro e
  have h := focus_probe ht zero_lt_one δ k
  rw [e,Unified.Local17.Physical.moment_zero,mul_one] at h
  exact (mul_pos (Real.rpow_pos_of_pos ht (-k)) (moment_pos ⟨δ,nd⟩ ht)).ne h

/-- The proxy law is constant in its time argument. Its only use is
    to call ordered_push_joint at s=b/t, which need not be at most 1. -/
theorem restore_law (scale : scaling K k) (ht : 0 < t) (hs : 0 < s)
    (et : 1-b = t) (es : t*s = b) (ν : FM) :
    full (rescaled K k t) k s ν = full K k b ν := by
  have h := scale t t 0 ht ht.le le_rfl ν
  rw [div_self ht.ne',Real.toNNReal_one] at h
  rw [full,full,Kernel.map_apply _ (focus_meas _ _ _),
    Kernel.map_apply _ (focus_meas _ _ _),et]
  change (K 1 (focus t k 0 ν)).map (focus s k 0) = _
  rw [← h,Measure.map_map (focus_meas _ _ _) (focus_meas _ _ _)]
  have e : focus s k 0 ∘ focus t k 0 = focus b k 0 := by
    funext μ
    exact (focus_mul hs ht k μ).trans (by rw [es])
  rw [e]

theorem pair_joint (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (nd : δ ≠ 0) (ht : 0 < t) (hs : 0 < s) (et : 1-b = t) (es : t*s = b)
    (w : OrderedWeakPair.{0} i γ (focus t (powerIndex (orderedAlpha i) γ) 0 ν)
      (focus t (powerIndex (orderedAlpha i) γ) 0 δ)) :
    let K := orderedKernel.{0} i hg
    let k := powerIndex (orderedAlpha i) γ
    ∃ p, orderedFullLaw K k b (ν+δ) ν p ∧
      ∀ R : ℝ, p.real (agree R)ᶜ = originalWindow w 1 (Real.sqrt s * R) := by
  let K := orderedKernel.{0} i hg
  let k := powerIndex (orderedAlpha i) γ
  let J := rescaled K k t
  letI := w.m
  letI := w.pr
  letI := w.rc
  letI := w.ic
  have actual := ordered_actual.{0} hg
  have hx : Measurable (w.X 1) ∧ w.P.map (w.X 1) = J (1-s).toNNReal (ν+δ) := by
    change _ ∧ _ = K 1 (focus t k 0 (ν+δ))
    rw [focus_sum]
    exact ordered_weak_law hg (plus_nonzero (focus_nonzero ht k nd) _) w.upper 1
  have hu : Measurable (w.U 1) ∧ w.P.map (w.U 1) = J (1-s).toNNReal ν := by
    change _ ∧ _ = K 1 (focus t k 0 ν)
    rcases w.lower with ⟨nz,h⟩ | ⟨e,hu⟩
    · exact ordered_weak_law hg nz h 1
    · have z : K 1 (focus t k 0 ν) = Measure.dirac 0 :=
        (congrArg (K 1) e).trans ((actual_states actual).2.2 1)
      rw [hu,z]
      change Measurable (fun _ : w.Ω => (0:FM)) ∧ w.P.map (fun _ => (0:FM)) = _
      exact ⟨measurable_const,by rw [Measure.map_const,measure_univ,one_smul]⟩
  obtain ⟨p,⟨pr,mx,mu,ord⟩,eq⟩ := ordered_push_joint (K := J) (s := s) hs k hx hu
    (Z := w.Z 1) (w.split.mono fun _ h => h 1)
  have law := restore_law (actual_scaling actual) ht hs et es
  exact ⟨p,⟨pr,mx.trans (law _),mu.trans (law _),ord⟩,eq⟩

theorem local_ordered (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (windows : UnitWindows i γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    localSurvival (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) b := by
  let t := 1-b
  let s := b/t
  let k := powerIndex (orderedAlpha i) γ
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hb.2,sub_le_self _ hb.1.le⟩
  have hs : 0 < s := div_pos hb.1 ht.1
  have es : t*s = b := mul_div_cancel₀ b ht.1.ne'
  intro R _
  obtain ⟨B,pb,choose⟩ := unit_pair hg windows (Real.sqrt s*R)
  obtain ⟨C,pc,heat⟩ := translated_heat ht k 0
  refine ⟨B*C,mul_nonneg pb pc,?_⟩
  intro μ ν le ne
  let δ := variation μ ν
  have sum : ν+δ = μ := by
    apply Subtype.ext
    rw [add_comm]
    exact variation_add_of_order le
  have nd : δ ≠ 0 := fun e => ne (sum.symm.trans (by rw [e,add_zero]))
  obtain ⟨w,occup⟩ := choose (focus t k 0 ν) (focus t k 0 δ) (focus_nonzero ht.1 k nd)
  obtain ⟨p,hp,eq⟩ := pair_joint (ν := ν) (b := b) hg nd ht.1 hs rfl es w
  rw [sum] at hp
  refine ⟨p,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,?_⟩
  rw [eq R,mul_assoc]
  exact occup.trans (mul_le_mul_of_nonneg_left (heat δ) pb)

theorem local_actual (a : actualLaw.{0} K α γ) (windows : DifferenceWindows α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    localSurvival K (powerIndex α γ) b := by
  rcases a with ⟨hg,rfl,rfl,_⟩ | ⟨e,hg,rfl,rfl,_⟩
  · exact local_ordered (i := none) hg (windows none rfl) hb
  · exact local_ordered (i := some e) hg (windows (some e) rfl) hb

end SHEUnified.Group12.Increment
end

#check SHEUnified.Group12.Increment.focus_sum
#print axioms SHEUnified.Group12.Increment.focus_sum
#check SHEUnified.Group12.Increment.focus_nonzero
#print axioms SHEUnified.Group12.Increment.focus_nonzero
#check SHEUnified.Group12.Increment.restore_law
#print axioms SHEUnified.Group12.Increment.restore_law
#check SHEUnified.Group12.Increment.pair_joint
#print axioms SHEUnified.Group12.Increment.pair_joint
#check SHEUnified.Group12.Increment.local_ordered
#print axioms SHEUnified.Group12.Increment.local_ordered
#check SHEUnified.Group12.Increment.local_actual
#print axioms SHEUnified.Group12.Increment.local_actual
