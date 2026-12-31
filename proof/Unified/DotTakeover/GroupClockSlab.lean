import Unified.DotTakeover.GroupClockUnweight

/- Restriction without a weight, so that the recovered stochastic
   integral takes values in precisely L²(Q). The adjoint argument
   is the one in Unified.Local20.Commute, with the unweighted map. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Unified.Conv InnerProductSpace
noncomputable section
namespace Unified.Local20.SignedCut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {σ : Ω → SignedMeasure ℝ} {b X H : Ω → Field} {a B N : ℝ}
    {M : ℝ≥0 → Ω → Conv.Space} {J L : ℝ≥0 → Ω → Hilbert}

private def crop (x : Conv.Space) : Hilbert := ((Lp.memLp x).mono_measure slab_le).toLp _

private theorem crop_ae (x : Conv.Space) : crop x =ᵐ[slab] x :=
  ((Lp.memLp x).mono_measure slab_le).coeFn_toLp

private def cropLinear : Conv.Space →ₗ[ℝ] Hilbert where
  toFun := crop
  map_add' x y := by
    apply Lp.ext
    filter_upwards [crop_ae (x+y),Lp.coeFn_add (crop x) (crop y),
      crop_ae x,crop_ae y,ae_mono slab_le (Lp.coeFn_add x y)] with p ha hb hc hd he
    rw [ha,hb,Pi.add_apply,hc,hd,he,Pi.add_apply]
  map_smul' c x := by
    change crop (c • x) = c • crop x
    apply Lp.ext
    filter_upwards [crop_ae (c • x),Lp.coeFn_smul c (crop x),
      crop_ae x,ae_mono slab_le (Lp.coeFn_smul c x)] with p ha hb hc hd
    rw [ha,hb,Pi.smul_apply,hc,hd,Pi.smul_apply]

private theorem crop_norm (x : Conv.Space) : ‖crop x‖ ≤ ‖x‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (crop_ae x)]
  exact ENNReal.toReal_mono (Lp.memLp x).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ slab_le)

def physical : Conv.Space →L[ℝ] Hilbert :=
  cropLinear.mkContinuous 1 (fun x => by rw [one_mul]; exact crop_norm x)

theorem physical_ae (x : Conv.Space) : physical x =ᵐ[slab] x := crop_ae x

theorem physical_norm (x : Conv.Space) : ‖physical x‖ ≤ ‖x‖ := crop_norm x

def slabDriver (H : Ω → Field) (s : ℝ≥0) (w : Ω) (z : ℝ) :=
  physical (rawDriver H s w z)

omit m in
theorem slabDriver_ae (H : Ω → Field) (s : ℝ≥0) (w : Ω) (z : ℝ) :
    slabDriver H s w z =ᵐ[slab] fun p =>
      H w (s,z) * (if (s:ℝ) < p.1 then heatKernel (p.1-s) (p.2-z) else 0) := by
  filter_upwards [physical_ae (rawDriver H s w z),
    ae_mono slab_le (Lp.coeFn_smul (H w (s,z)) (Conv.atom 1 s z)),
    ae_mono slab_le (Conv.atom_ae 1 s z),slab_interior] with p hp hq hu ht
  change physical (rawDriver H s w z) p = _
  rw [hp,rawDriver,hq,Pi.smul_apply,smul_eq_mul,hu,NNReal.coe_one,
    show z-p.2 = -(p.2-z) by ring,heatKernel_neg]
  simp only [ht.2,and_true]

theorem slab_pred (p : Tail.Pred F (readField H)) :
    Tail.Pred F (slabDriver H) := (raw_pred p).comp physical.continuous.measurable

theorem slab_clock (ha : 0 < a)
    (hf : ∀ᵐ w ∂P, Tail.clock a 0 1 (rawDriver H) w ≠ ∞) :
    ∀ᵐ w ∂P, Tail.clock a 0 1 (slabDriver H) w ≠ ∞ := by
  filter_upwards [hf] with w hw
  exact ne_top_of_le_ne_top hw (Tail.clock_mono ha.le (fun _ _ _ => crop_norm _) _ _ _)

variable {ι κ : Type*} {e : HilbertBasis ι ℝ Hilbert} {d : HilbertBasis κ ℝ Conv.Space}

private theorem by_coordinates [Countable ι] (e : HilbertBasis ι ℝ Hilbert)
    (h : ∀ i, ∀ᵐ ω ∂P, ∀ t, ⟪physical.adjoint (e i),M t ω⟫_ℝ = ⟪e i,L t ω⟫_ℝ) :
    ∀ᵐ ω ∂P, ∀ t, physical (M t ω) = L t ω := by
  filter_upwards [ae_all_iff.mpr h] with ω hw t
  apply e.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    ← ContinuousLinearMap.adjoint_inner_left]
  exact hw i t

variable [Countable ι] [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem walsh_physical {W : WhiteNoise P F} {p : Tail.Pred F (readField H)}
    {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (rawDriver H) ω ≠ ∞}
    {hg : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (slabDriver H) ω ≠ ∞}
    (hM : Tail.Walsh W d (raw_pred p) hf M) (hL : Tail.Walsh W e (slab_pred p) hg L) :
    ∀ᵐ ω ∂P, ∀ t, physical (M t ω) = L t ω := by
  apply by_coordinates e
  intro i
  have he : (fun s ω z => ⟪physical.adjoint (e i),
      Tail.window 0 1 (rawDriver H) s ω z⟫_ℝ) =
      (fun s ω z => ⟪e i,Tail.window 0 1 (slabDriver H) s ω z⟫_ℝ) := by
    funext s ω z
    simp only [Tail.window,ContinuousLinearMap.adjoint_inner_left]
    split <;> simp [slabDriver]
  have hr := hM.scalarize (physical.adjoint (e i))
  rw [he] at hr
  obtain ⟨_,_,hm⟩ := hr
  obtain ⟨_,_,hl⟩ := hL.scalarize (e i)
  filter_upwards [hm,hl] with ω h₁ h₂ t using (h₁ t).trans (h₂ t).symm

theorem jump_physical {A : Set Stable.Point} (hA : MeasurableSet A) {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (p : Tail.Pred F (readField H))
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 (rawDriver H) ω ≠ ∞)
    (hg : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 (slabDriver H) ω ≠ ∞)
    (hM : Tail.Jump d D (rawDriver H) 0 1 A M)
    (hL : Tail.Jump e D (slabDriver H) 0 1 A L) :
    ∀ᵐ ω ∂P, ∀ t, physical (M t ω) = L t ω := by
  apply by_coordinates e
  intro i
  have hr := hM.scalarize (raw_pred p) hA hf (physical.adjoint (e i))
  have he : (fun ω s z => ⟪physical.adjoint (e i),rawDriver H s ω z⟫_ℝ) =
      (fun ω s z => ⟪e i,slabDriver H s ω z⟫_ℝ) := by
    funext ω s z
    rw [ContinuousLinearMap.adjoint_inner_left, slabDriver]
  rw [he] at hr
  exact hr.unique (hL.scalarize (slab_pred p) hA hg (e i))


end Unified.Local20.SignedCut
#print axioms Unified.Local20.SignedCut.slabDriver_ae
#print axioms Unified.Local20.SignedCut.walsh_physical
#print axioms Unified.Local20.SignedCut.jump_physical
