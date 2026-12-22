import UltimateL_WoodinWitness
import YesMetaZFC.Model.SetTheory.Internal.FormulaFiniteRank
import UltimateL_CaptureProducts
import UltimateL_PrelimCardinal

namespace UltimateL.Sealing.SC
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel

universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {C : M.Models ZFC} {CN : N.Models ZFC}
    {ω κ δ α β X V A U e ν L F K R b θ H T x y z a : M.Domain}
    {j : M.Domain → N.Domain} {s W π σ : N.Domain} {c : M.Domain → N.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "ZN" => ZFC.models_zf_l CN
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

/-- Truth for an assignment in a membership-full copy, even for the
source's nonstandard internal formula codes. -/
theorem copy_truth (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (zM : M.Models ZF) (zN : N.Models ZF) {q f : M.Domain}
    (hw : M.IsOmega ω) (ew : N.IsOmega (e ω))
    (hm : Smdl_d (kp_pair_l (ZF.modelsKP zM)) a X R)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP zM)) ω K)
    (hq : M.mem q K) (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP zM)) f ω X) :
    Satisfies_d (kp_pair_l (ZF.modelsKP zM)) ω a q f ↔
    Satisfies_d (kp_pair_l (ZF.modelsKP zN)) (e ω) (e a) (e q) (e f) := by
  let iM := kp_pair_l (ZF.modelsKP zM)
  let iN := kp_pair_l (ZF.modelsKP zN)
  obtain ⟨n,F,r,ha⟩ := (codes q).mp hq
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using iM
  obtainₛ D, hD := ⟪(e ω) ⟶ (e X)⟫ using iN
  have em := image_smdl_l e inj full (ZF.modelsKP zM) (ZF.modelsKP zN) hm
  have ea : Sformula_d iN (e ω) (e q) (e n) (e F) (e r) :=
    ⟨image_kpair_l e full ha.1,(image_sfm_l e inj full zM zN hw ew).mp ha.2.1,
      (image_member_l e inj full).mpr ha.2.2⟩
  exact (satisfies_decode_l iM zM.1 hm ha hE).trans
    ((image_ssat_l e inj full zM zN hw ew ha.2.1 ha.2.2 hE hD ((hE f).mpr hf)).trans
      (satisfies_decode_l iN zN.1 em ea hD).symm)

theorem copy_function (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (zM : M.Models ZF) (zN : N.Models ZF) {f : M.Domain}
    (fn : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP zN)) (e f) (e ω) (e X)) :
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP zM)) f ω X := by
  apply fn0_function_l (ZF.modelsKP zM)
  transferₛ from (fn0_of_function_l (ZF.modelsKP zN) fn) via e

section

variable (h : CaptureModel.Seed C CN δ T j s)

include h in
theorem el_truth {q f : M.Domain} :
    Satisfies_d I ω a q f ↔ Satisfies_d J (j ω) (j a) (j q) (j f) := by
  let φ : Formula 1 4 := satisfies_m (𝒞 := kpair_convention_l) (.bound 3) (.bound 2) (.bound 1) .newest
  let ρ : Env M 4 := ⟨Fin.cases f (Fin.cases q (Fin.cases a (fun _ => ω))),fun _ => ω⟩
  let η : Env N 4 := ⟨fun n => j (ρ.bound n),fun _ => j ω⟩
  exact (satisfies_sat_l I Z.1 ρ (.bound 3) (.bound 2) (.bound 1) .newest).symm.trans
    ((h.el φ (by simp -implicitDefEqProofs [φ]) ρ η (fun _ => rfl)).symm.trans
      (satisfies_sat_l J ZN.1 η (.bound 3) (.bound 2) (.bound 1) .newest))

include h in
theorem el_smem (hm : Smem_d I a X R) : Smem_d J (j a) (j X) (j R) := by
  let φ : Formula 1 3 := smem_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest
  let ρ : Env M 3 := ⟨Fin.cases R (Fin.cases X (fun _ => a)),fun _ => a⟩
  let η : Env N 3 := ⟨fun n => j (ρ.bound n),fun _ => j a⟩
  exact (smem_sat_l J η (.bound 2) (.bound 1) .newest).mp
    ((h.el φ (by simp -implicitDefEqProofs [φ]) ρ η (fun _ => rfl)).mpr
      ((smem_sat_l I ρ (.bound 2) (.bound 1) .newest).mpr hm))

include h in
theorem el_function {f : M.Domain} (hf : M.IsSetFunctionFromTo I f ω X) :
    N.IsSetFunctionFromTo J (j f) (j ω) (j X) := by
  let φ : Formula 1 3 := fn0_m (.bound 2) (.bound 1) .newest
  let ρ : Env M 3 := ⟨Fin.cases f (Fin.cases X (fun _ => ω)),fun _ => ω⟩
  let η : Env N 3 := ⟨fun n => j (ρ.bound n),fun _ => j ω⟩
  exact fn0_function_l (ZF.modelsKP ZN) ((fn0_sat_l ZN.1 η (.bound 2) (.bound 1) .newest).mp
    ((h.el φ (by simp -implicitDefEqProofs [φ]) ρ η (fun _ => rfl)).mpr
      ((fn0_sat_l Z.1 ρ (.bound 2) (.bound 1) .newest).mpr (fn0_of_function_l (ZF.modelsKP Z) hf))))

end

variable (h : CaptureModel.Seed C CN δ T j s) (d : CutCopy M N T j s W π σ c)
    (sc : Intro.SupercompactAt (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ) (rv : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ V) (vt : M.mem V T)
    (wd : M.mem ω δ) (hw : M.IsOmega ω)
    (top : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T) (lim : M.IsLimitOrdinal θ)

include h d sc rv vt wd in
theorem old_assignment {p g : N.Domain}
    (gr : ∀ x, M.mem x X → Rd_entry_d (c x) (j x) p)
    (xt : M.mem X T)
    (ft : M.mem F T) (hf : M.IsSetFunctionFromTo I F ω X)
    (hg : N.IsSetFunctionFromTo J g (j ω) (j X))
    (ha : Smap_assign_d J (j ω) p (c F) g) : g = j F := by
  have wv := ZF.v_ordinal_mem_l I Z rv wd
  have wt := d.source V vt ω wv
  have eq := d.fixed h sc rv vt wv
  have fn := el_function h hf
  apply Fn0_d.ext_l ZN.1 (fn0_of_function_l (ZF.modelsKP ZN) hg)
    (fn0_of_function_l (ZF.modelsKP ZN) fn)
  intro i hi
  obtain ⟨n,nw,rfl⟩ := (d.at_mem wt i).mp (eq.symm ▸ hi)
  obtain ⟨x,xx,nx⟩ := hf.2.2 n nw
  have cn := d.fixed h sc rv vt (v_transitive_l I rv ω wv n nw)
  exact ⟨j x,ha (c n) hi (c x) (j x) ((d.edge (d.source ω wt n nw)
      (d.source X xt x xx) ft).mpr nx) (gr _ xx),
    cn.symm ▸ (Elementary.entry h.el (ZF.modelsKP Z) (ZF.modelsKP ZN) n x F).mpr nx⟩

include h d sc rv vt wd hw in
theorem fixed_code {q : M.Domain} (codes : Scode_d I ω K) (hq : M.mem q K) :
    c q = j q := by
  obtain ⟨n,F,k,code⟩ := (codes q).mp hq
  obtain ⟨D,rd⟩ := ZF.v_exists_l I Z (hw.isOrdinal (ZF.modelsKP Z))
  exact d.fixed h sc rv vt (v_transitive_l I rv D (ZF.v_mem_l I Z rd rv wd)
    q (sformula_finite_rank_l Z hw rd code))

include h d sc rv vt wd hw top lim in
/-- The inverse collapse, restricted to a set in the cut, is genuinely
elementary for the target's internal language. We compare satisfaction
using the two membership-full copies of Vθ, not a reflection argument
limited to externally finite formulas. -/
theorem internal_map {p : N.Domain}
    (nt : Nonempty {x // M.mem x T}) (zt : (rt_model_l T nt).Models ZF)
    (xt : M.mem X T) (nx : ∃ x, M.mem x X)
    (fn : N.IsSetFunctionFromTo J p (c X) (j X))
    (gr : ∀ x, M.mem x X → Rd_entry_d (c x) (j x) p) :
    ∃ P Q, Spred_emb_d J (j ω) (c X) P (j X) Q p := by
  let D := rt_model_l T nt
  let Kt := ZF.modelsKP zt
  let It := kp_pair_l Kt
  let v : D.Domain → M.Domain := Subtype.val
  let t : D.Domain → N.Domain := fun x => c x.val
  have iv : Function.Injective v := fun _ _ eq => Subtype.ext eq
  have it : Function.Injective t := fun x y eq => Subtype.ext (d.inj x.property y.property eq)
  have fv (x : D.Domain) (y : M.Domain) : M.mem y (v x) ↔ ∃ z, D.mem z x ∧ v z = y :=
    ⟨fun hy => ⟨⟨y,d.source _ x.property _ hy⟩,hy,rfl⟩,fun ⟨_,hz,eq⟩ => eq ▸ hz⟩
  have ft (x : D.Domain) (y : N.Domain) : N.mem y (t x) ↔ ∃ z, D.mem z x ∧ t z = y :=
    (d.at_mem x.property y).trans
      ⟨fun ⟨w,hw',eq⟩ => ⟨⟨w,d.source _ x.property _ hw'⟩,hw',eq⟩,
       fun ⟨w,hw',eq⟩ => ⟨w.val,hw',eq⟩⟩
  have wv := ZF.v_ordinal_mem_l I Z rv wd
  have wt := d.source V vt ω wv
  have eq := d.fixed h sc rv vt wv
  let w : D.Domain := ⟨ω,wt⟩
  let Y : D.Domain := ⟨X,xt⟩
  have tw : D.IsOmega w := rt_omega_l d.source nt Z.1 w hw
  have nw : N.IsOmega (c ω) := eq.symm ▸ Elementary.omega h.el hw
  change N.IsOmega (t w) at nw
  have ny : ∃ x, D.mem x Y := nx.elim fun x hx => ⟨⟨x,d.source X xt x hx⟩,hx⟩
  obtain ⟨b,S,sm⟩ := smdl_membership_l It zt ny
  have old := image_smem_l v iv fv Kt (ZF.modelsKP Z) sm
  have left := image_smem_l t it ft Kt (ZF.modelsKP ZN) sm
  have right := el_smem h old
  obtain ⟨o,ho⟩ := KP.exists_empty (ZF.modelsKP ZN)
  refine ⟨o,o,t b,t S,j (v b),j (v S),left.empty_pred_l J ho,right.empty_pred_l J ho,
    ⟨fn,?_⟩,?_⟩
  · intro u z y uy zy
    obtain ⟨x,hx,rfl⟩ := (d.at_mem xt u).mp (fn.input_mem_of_pairMember uy)
    obtain ⟨x',hx',rfl⟩ := (d.at_mem xt z).mp (fn.input_mem_of_pairMember zy)
    exact congrArg c (h.inj ((fn.1.2 _ _ _ (gr x hx) uy).trans (fn.1.2 _ _ _ zy (gr x' hx'))))
  · obtain ⟨K,codes⟩ := scode_exists_l It zt tw
    have oldcodes := image_scode_l v iv fv zt Z tw hw codes
    have newcodes := image_scode_l t it ft zt ZN tw nw codes
    refine ⟨t K,eq ▸ (show Scode_d J (c ω) (t K) from newcodes),?_⟩
    intro q f g hq hf hg assign
    obtain ⟨q',hq',rfl⟩ := (ft K q).mp hq
    have eq' := fixed_code h d sc rv vt wd hw oldcodes ((image_member_l v iv fv).mpr hq')
    obtain ⟨f',f't,rfl⟩ := d.function_copy Z ZN top lim wt xt
      (show N.IsSetFunctionFromTo J f (c ω) (c X) from eq.symm ▸ hf)
    let a : D.Domain := ⟨f',f't⟩
    have hf' := (d.function Z ZN wt xt f't).mp
      (show N.IsSetFunctionFromTo J (c f') (c ω) (c X) from eq.symm ▸ hf)
    have fa := copy_function (ω := w) (X := Y) (f := a) v iv fv zt Z hf'
    have ga := old_assignment h d sc rv vt wd gr xt f't hf' hg assign
    have tr := (copy_truth t it ft zt ZN tw nw sm.1 codes hq' fa).symm.trans
      ((copy_truth v iv fv zt Z tw hw sm.1 codes hq' fa).trans (el_truth h))
    change Satisfies_d J (c ω) (t b) (c (v q')) (c f') ↔
      Satisfies_d J (j ω) (j (v b)) (j (v q')) (j f') at tr
    rw [eq,← eq',← ga] at tr
    exact tr

end UltimateL.Sealing.SC
