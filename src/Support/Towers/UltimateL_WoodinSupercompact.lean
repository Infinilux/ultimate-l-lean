import UltimateL_WoodinMap
import YesMetaZFC.Model.SetTheory.Internal.FormulaFiniteRank
import UltimateL_CaptureProducts
import UltimateL_PrelimCardinal


/-! # Inaccessibility and small embeddings in the normal ultrapower -/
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

theorem inaccessible_copy
    (zM : M.Models ZF) (zN : N.Models ZF)
    (d : CutCopy M N T j s W π σ c)
    (top : V_d (kp_pair_l (ZF.modelsKP zM)) θ T) (lim : M.IsLimitOrdinal θ)
    (at' : M.mem α T) (wa : M.mem ω α)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP zM)) α)
    (st : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP zM)) α) :
    N.mem (c ω) (c α) ∧ N.IsRegularCardinal (kp_pair_l (ZF.modelsKP zN)) (c α) ∧
      N.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP zN)) (c α) := by
  let iM := kp_pair_l (ZF.modelsKP zM)
  obtain ⟨γ,gt,ag⟩ := lim.2.2 α (ZF.v_ordinal_height_l zM top reg.isCardinal.1 at')
  obtain ⟨Y,ry⟩ := ZF.v_exists_l iM zM (lim.1.mem gt)
  have yt := ZF.v_mem_l iM zM ry top gt
  have cy := d.rank zM zN top lim (ZF.v_ordinal_mem_l iM zM top gt) yt ry
  have enter {x} (hx : M.mem x Y) := d.source Y yt x hx
  have lift {x} (hx : M.mem x Y) := (d.mem (enter hx) yt).mpr hx
  obtain ⟨wy,ay,sat⟩ := sc_v_inaccessible_l zM ry (ZF.v_ordinal_mem_l iM zM ry ag) wa reg st
  refine sc_v_inaccessible_read_l zN cy ⟨lift wy,lift ay,?_⟩
  let n : Nonempty {x // M.mem x Y} := ⟨⟨ω,wy⟩⟩
  let n' : Nonempty {x // N.mem x (c Y)} := ⟨⟨c ω,lift wy⟩⟩
  let D := rt_model_l Y n
  let D' := rt_model_l (c Y) n'
  let f : D.Domain → D'.Domain := fun x => ⟨c x.val,lift x.property⟩
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,eq⟩ := (d.at_mem yt _).mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  have mem (x y : D.Domain) : D.mem x y ↔ D'.mem (f x) (f y) :=
    (d.mem (enter x.property) (enter y.property)).symm
  let ρ : Env D 2 := ⟨Fin.cases ⟨α,ay⟩ (fun _ => ⟨ω,wy⟩),fun _ => ⟨ω,wy⟩⟩
  let η : Env D' 2 := ⟨Fin.cases ⟨c α,lift ay⟩ (fun _ => ⟨c ω,lift wy⟩),fun _ => ⟨c ω,lift wy⟩⟩
  have ee : image_env_l (M := D) (N := D') f ρ = η := by
    unfold image_env_l η
    congr 1
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    exact rfl
  have truth := (formula_image_l (M := D) (N := D') f onto mem (sc_inaccessible_m (.bound 1) .newest) ρ).mp sat
  rw [ee] at truth
  exact truth

theorem el_ordinal (el : Elementary M N j) (ord : M.IsOrdinal x) : N.IsOrdinal (j x) := by
  let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  let η : Env N 1 := ⟨fun _ => j x,fun _ => j x⟩
  exact (Formula.satisfies_isOrdinal_iff η .newest).mp
    ((el (Formula.isOrdinal .newest) (by simp -implicitDefEqProofs) ρ η (fun _ => rfl)).mpr
      ((Formula.satisfies_isOrdinal_iff ρ .newest).mpr ord))

theorem el_transitive (el : Elementary M N j) (tr : M.TransitiveSet x) : N.TransitiveSet (j x) := by
  let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  let η : Env N 1 := ⟨fun _ => j x,fun _ => j x⟩
  exact (Formula.satisfies_isTransitive_iff η .newest).mp
    ((el (Formula.isTransitive .newest) (by simp -implicitDefEqProofs) ρ η (fun _ => rfl)).mpr
      ((Formula.satisfies_isTransitive_iff ρ .newest).mpr tr))

/-- The normal ultrapower sees a small elementary embedding with the
requested parameters. Both the graph and its domain lie in the target.
The proof uses no external well-foundedness of either model. -/
theorem small_in_image (h : CaptureModel.Seed C CN δ T j s) (sc : Intro.SupercompactAt I δ)
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (rv : V_d I δ V) (av : M.MemberSubset A V)
    (da : M.mem δ α) (reg : M.IsRegularCardinal I α) (st : M.IsStrongLimitCardinal I α)
    (rx : V_d I α X) (at' : M.mem α θ)
    (regT : M.IsRegularCardinal I θ) (stT : M.IsStrongLimitCardinal I θ)
    (top : V_d I θ T) : Small_d J (j ω) (j δ) (j V) (j A) := by
  have oa := reg.isCardinal.1
  have od := oa.mem da
  have wa := oa.transitive δ da ω wd
  have wt := regT.isCardinal.1.transitive α at' ω wa
  have lim := regT.isLimitOrdinal
  have ax := ZF.v_ordinal_mem_l I Z top at'
  have dx := ZF.v_ordinal_mem_l I Z rx da
  have vx := ZF.v_mem_l I Z rv rx da
  have aX := v_subset_mem_l I rx vx av
  have xt := ZF.v_mem_l I Z rx top at'
  have tt := v_transitive_l I top
  have vt := tt X xt V vx
  have dt := tt X xt δ dx
  have nt : Nonempty {x // M.mem x T} := ⟨⟨X,xt⟩⟩
  obtain ⟨_,_,mt,zt⟩ := zc_inaccessible_l C hw wt regT stT top
  obtain ⟨W,π,σ,c,d⟩ := h.cut tt
  obtain ⟨p,fn,res⟩ := d.restriction ZN h xt
  have gr x (xx : M.mem x X) : Rd_entry_d (c x) (j x) p :=
    (res _ _).mpr ⟨(d.mem (tt X xt x xx) xt).mpr xx,
      (d.collapse.converse _ _).mpr (d.graph x (tt X xt x xx))⟩
  have nw := d.fixed h sc rv vt (ZF.v_ordinal_mem_l I Z rv wd)
  obtain ⟨P,Q,emb⟩ := internal_map h d sc rv vt wd hw top lim nt
    (ZFC.models_zf_l (zt.membership_l I Z hw mt nt)) xt ⟨δ,dx⟩ fn gr
  obtain ⟨wca,rc,sc'⟩ := inaccessible_copy Z ZN d top lim ax wa reg st
  have crit : Wd_crit_d J (c X) p (c δ) (j δ) := by
    refine ⟨d.ordinal Z ZN top dt od,(d.mem dt xt).mpr dx,el_ordinal h.el od,gr δ dx,?_,?_⟩
    · intro eq
      exact KP.mem_irrefl_d (ZF.modelsKP ZN) (j δ) (eq ▸ d.moved h sc rv vt dt)
    · intro x hx
      obtain ⟨a,ad,rfl⟩ := (d.at_mem dt x).mp hx
      have fx := d.fixed h sc rv vt (ZF.v_ordinal_mem_l I Z rv ad)
      exact (show N.PairMember J (c a) (j a) p from gr a (v_transitive_l I rx δ dx a ad)) |>
        fun e => by rwa [← fx] at e
  have cx := d.rank Z ZN top lim ax xt rx
  refine ⟨c α,d.bound h sc top ax oa,c δ,(d.mem dt ax).mpr da,c X,j X,p,P,Q,c V,c A,
    nw ▸ wca,rc,sc',cx,el_transitive h.el (v_transitive_l I rx),
    (Elementary.mem h.el V X).mpr vx,emb,crit,(d.mem vt xt).mpr vx,
    (d.mem (tt X xt A aX) xt).mpr aX,gr _ vx,gr _ aX,?_⟩
  intro x hx
  obtain ⟨a,av',rfl⟩ := (d.at_mem vt x).mp hx
  exact (show N.mem (c a) (j A) ↔ M.mem a A by
      rw [d.fixed h sc rv vt av',Elementary.mem h.el]).trans
    (d.mem (tt V vt a av') (tt X xt A aX)).symm

theorem reflect_small (h : CaptureModel.Seed C CN δ T j s)
    (small' : Small_d J (j ω) (j δ) (j V) (j A)) : Small_d I ω δ V A := by
  let φ : Formula 1 4 := small_m (𝒞 := kpair_convention_l) (.bound 3) (.bound 2) (.bound 1) .newest
  let ρ : Env M 4 := ⟨Fin.cases A (Fin.cases V (Fin.cases δ (fun _ => ω))),fun _ => ω⟩
  let η : Env N 4 := ⟨fun n => j (ρ.bound n),fun _ => j ω⟩
  exact (small_sat_l I Z.1 ρ (.bound 3) (.bound 2) (.bound 1) .newest).mp
    ((h.el φ (by simp -implicitDefEqProofs [φ]) ρ η (fun _ => rfl)).mp
      ((small_sat_l J ZN.1 η (.bound 3) (.bound 2) (.bound 1) .newest).mpr small'))

/-- Two inaccessible ranks above δ suffice to carry out the argument.
The hypothesis is stated explicitly so that its use can be tracked. -/
theorem woodin_of_ranks (sc : Intro.SupercompactAt I δ)
    (da : M.mem δ α) (reg : M.IsRegularCardinal I α) (st : M.IsStrongLimitCardinal I α)
    (at' : M.mem α θ) (regT : M.IsRegularCardinal I θ) (stT : M.IsStrongLimitCardinal I θ) :
    Woodin_d I δ := by
  obtain ⟨hw',stD,_⟩ := Prelim.inaccessible C sc
  obtain ⟨ω,hw,od,wd⟩ := sc.1
  obtain ⟨V,rv⟩ := ZF.v_exists_l I Z od.1
  obtain ⟨X,rx⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  obtain ⟨T,top⟩ := ZF.v_exists_l I Z regT.isCardinal.1
  obtain ⟨N,CN,j,s,h⟩ := supercompact_seed C sc T
  refine ⟨ω,V,hw,wd,hw',stD,rv,fun A av => ?_⟩
  exact strength C hw wd hw' stD rv av (reflect_small h
    (small_in_image h sc hw wd rv av da reg st rx at' regT stT top))

/-- In the hypotheses of Poveda §3 the proper class of Woodins supplies
both ranks; the chosen supercompact need not be moved or replaced. -/
theorem woodin (sc : Intro.SupercompactAt I δ)
    (pc : Wd_proper_d I) : Woodin_d I δ := by
  obtain ⟨_,_,card,_⟩ := sc.1
  obtain ⟨α,da,_,_,_,_,reg,st,_⟩ := pc δ card.1
  obtain ⟨θ,at',_,_,_,_,regT,stT,_⟩ := pc α reg.isCardinal.1
  exact woodin_of_ranks (C := C) sc da reg st at' regT stT

end UltimateL.Sealing.SC
