import UltimateL_WoodinSupercompact
import YesMetaZFC.Model.SetTheory.Internal.FormulaFiniteRank
import UltimateL_CaptureProducts
import UltimateL_PrelimCardinal


/-! # The chosen supercompact is a limit of Woodin cardinals -/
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

/-- The internal satisfaction relation on a set-sized structure can be
transported through the two full copies of the cut. -/
theorem copy_predicate {Y B : M.Domain} (d : CutCopy M N T j s W π σ c)
    (nt : Nonempty {x // M.mem x T}) (zt : (rt_model_l T nt).Models ZF)
    (wt : M.mem ω T) (hw : M.IsOmega ω) (nw : N.IsOmega (c ω))
    (xt : M.mem X T) (at' : M.mem A T) (yt : M.mem Y T)
    (bt : M.mem B T) (et : M.mem e T)
    (emb : Spred_emb_d I ω X A Y B e) :
    Spred_emb_d J (c ω) (c X) (c A) (c Y) (c B) (c e) := by
  let D := rt_model_l T nt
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
  let w : D.Domain := ⟨ω,wt⟩
  have tw : D.IsOmega w := rt_omega_l d.source nt Z.1 w hw
  obtain ⟨q,U,r,V,left,right,map⟩ := reflect_spred_emb_l v iv fv zt Z
    (X := ⟨X,xt⟩) (A := ⟨A,at'⟩) (Y := ⟨Y,yt⟩) (B := ⟨B,bt⟩) (j := ⟨e,et⟩) tw hw emb
  exact ⟨t q,t U,t r,t V,image_spred_l t it ft (ZF.modelsKP zt) (ZF.modelsKP ZN) left,
    image_spred_l t it ft (ZF.modelsKP zt) (ZF.modelsKP ZN) right,
    image_smap_l t it ft zt ZN tw nw left.1 right.1 map⟩

/-- Woodinness transfers to a collapsed copy of a rank cut. The codomain need
not be externally well-founded: all its subsets of the copied Vδ have
representatives in the source, by the normal ultrapower trace. -/
theorem woodin_copy (h : CaptureModel.Seed C CN δ T j s) (sc : Intro.SupercompactAt I δ)
    (d : CutCopy M N T j s W π σ c) (wd : Woodin_d I δ)
    (dt : M.mem δ θ) (regT : M.IsRegularCardinal I θ)
    (stT : M.IsStrongLimitCardinal I θ) (top : V_d I θ T) : Woodin_d J (c δ) := by
  obtain ⟨ω,X,hw,wo,reg,st,rx,large⟩ := wd
  have lim := regT.isLimitOrdinal
  have dd := ZF.v_ordinal_mem_l I Z top dt
  have xt := ZF.v_mem_l I Z rx top dt
  have wt := d.source δ dd ω wo
  have wx := ZF.v_ordinal_mem_l I Z rx wo
  have nt : Nonempty {x // M.mem x T} := ⟨⟨X,xt⟩⟩
  obtain ⟨_,_,mt,zt⟩ := zc_inaccessible_l C hw (regT.isCardinal.1.transitive δ dt ω wo) regT stT top
  have zt' := ZFC.models_zf_l (zt.membership_l I Z hw mt nt)
  have nw : N.IsOmega (c ω) := (d.fixed h sc rx xt wx).symm ▸ Elementary.omega h.el hw
  obtain ⟨wo',reg',st'⟩ := inaccessible_copy Z ZN d top lim dd wo reg st
  refine ⟨c ω,c X,nw,wo',reg',st',d.rank Z ZN top lim dd xt rx,?_⟩
  intro A' av
  obtain ⟨A,at',rfl⟩ := d.subset_copy Z ZN top xt av
  obtain ⟨κ,kd,strong⟩ := large A ((d.sub at' xt).mp av)
  have kt := d.source δ dd κ kd
  refine ⟨c κ,(d.mem kt dd).mpr kd,?_⟩
  intro ν' nd
  obtain ⟨ν,vd,rfl⟩ := (d.at_mem dd ν').mp nd
  have vt := d.source δ dd ν vd
  obtain ⟨Y,B,f,R,k,ty,yx,dy,rr,ry,emb,crit,vk,agree⟩ := strong ν vd
  have yt := v_subset_mem_l I top xt yx
  have rt := v_subset_mem_l I top yt ry
  obtain ⟨a,U,b,V,left,right,map⟩ := emb
  have bt := v_subset_mem_l I top yt right.2.1
  have ft : M.mem f T := v_relation_mem_l I top lim xt (fun p hp => by
    obtain ⟨u,v,pair⟩ := map.1.1.1.1 p hp
    exact ⟨u,map.1.1.input_mem_of_pairMember ⟨p,pair,hp⟩,
      v,yx v (map.1.1.output_mem_of_pairMember ⟨p,pair,hp⟩),pair⟩)
  have it := d.source Y yt k (map.1.1.output_mem_of_pairMember crit.image)
  refine ⟨c Y,c B,c f,c R,c k,d.transitive yt ty,(d.sub yt xt).mpr yx,
    (d.sub dd yt).mpr dy,d.rank Z ZN top lim vt rt rr,(d.sub rt yt).mpr ry,
    copy_predicate (C := C) (CN := CN) d nt zt' wt hw nw xt at' yt bt ft
      ⟨a,U,b,V,left,right,map⟩,?_,(d.mem vt it).mpr vk,?_⟩
  · refine ⟨d.ordinal Z ZN top kt crit.ordinal,(d.mem kt xt).mpr crit.source,
      d.ordinal Z ZN top it crit.ordinal_image,(d.edge kt it ft).mpr crit.image,
      fun eq => crit.moved (d.inj kt it eq),?_⟩
    intro x hx
    obtain ⟨z,zk,rfl⟩ := (d.at_mem kt x).mp hx
    have zt'' := d.source κ kt z zk
    exact (d.edge zt'' zt'' ft).mpr (crit.fixed _ zk)
  · intro x hx
    obtain ⟨z,zr,rfl⟩ := (d.at_mem rt x).mp hx
    have zt'' := d.source R rt z zr
    exact (d.mem zt'' at').trans ((agree z zr).trans (d.mem zt'' bt).symm)

section Interval
variable {𝒞 : OrderedPairConvention} (L : 𝒞.Interpretation M)
set_predicate Between / between_m (γ δ) in M using L satisfies between_sat_l :=
  ⟪∃ ξ ∈ δ, γ ∈ ξ ∧ woodin_sat_l(ξ)⟫
end Interval

theorem reflect_interval {γ : M.Domain} (h : CaptureModel.Seed C CN δ T j s)
    (interval : Between J (j γ) (j δ)) : Between I γ δ := by
  let φ : Formula 1 2 := between_m (𝒞 := kpair_convention_l) (.bound 1) .newest
  let ρ : Env M 2 := ⟨Fin.cases δ (fun _ => γ),fun _ => γ⟩
  let η : Env N 2 := ⟨fun n => j (ρ.bound n),fun _ => j γ⟩
  exact (between_sat_l I Z.1 ρ (.bound 1) .newest).mp
    ((h.el φ (by simp -implicitDefEqProofs [φ]) ρ η (fun _ => rfl)).mp
      ((between_sat_l J ZN.1 η (.bound 1) .newest).mpr interval))

/-- Woodins are unbounded below the chosen supercompact. The witness in
the ultrapower is the collapsed copy of δ, strictly below j(δ). -/
theorem woodin_limit (sc : Intro.SupercompactAt I δ)
    (pc : Wd_proper_d I) :
    ∀ γ, M.mem γ δ → ∃ ξ, M.mem ξ δ ∧ M.mem γ ξ ∧ Woodin_d I ξ := by
  have wd := woodin (C := C) sc pc
  obtain ⟨_,_,reg,_⟩ := sc.1
  obtain ⟨θ,dt,_,_,_,_,regT,stT,_⟩ := pc δ reg.1
  obtain ⟨T,top⟩ := ZF.v_exists_l I Z regT.isCardinal.1
  obtain ⟨V,rv⟩ := ZF.v_exists_l I Z reg.1
  obtain ⟨N,CN,j,s,h⟩ := supercompact_seed C sc T
  obtain ⟨W,π,σ,c,d⟩ := h.cut (v_transitive_l I top)
  have dd := ZF.v_ordinal_mem_l I Z top dt
  have vt := ZF.v_mem_l I Z rv top dt
  have bound := d.moved h sc rv vt dd
  have small := woodin_copy h sc d wd dt regT stT top
  intro γ gd
  have eq := d.fixed h sc rv vt (ZF.v_ordinal_mem_l I Z rv gd)
  have below : N.mem (j γ) (c δ) := eq ▸ (d.mem (d.source δ dd γ gd) dd).mpr gd
  exact reflect_interval (γ := γ) h ⟨c δ,bound,below,small⟩

end UltimateL.Sealing.SC
